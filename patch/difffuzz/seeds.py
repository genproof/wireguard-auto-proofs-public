#!/usr/bin/env python3
import os, struct, random, sys
out = sys.argv[1]; os.makedirs(out, exist_ok=True)
S = b'\x11\x22\x33\x44\x55\x66\x77\x88'
def init(pe, s=0, mac=1): return bytes([3, pe, s, mac])
def cons_i(d, s=0, mut=0, keep=0): return bytes([4, d, s, mut, keep])
def resp(pe, s=0, mac=1): return bytes([5, pe, s, mac])
def cons_r(d, s=0, mut=0, keep=0): return bytes([6, d, s, mut, keep])
def begin(pe, c=0): return bytes([7, pe, c])
def clock_ns(): return bytes([0, 2, 1])   # + 1 s
A, B = 0, 2   # peer selectors: dev0.p0, dev1.p0
hs = init(A)+cons_i(1)+resp(B)+cons_r(0)+begin(A)+begin(B)
seeds = {}
seeds['full'] = S + hs
seeds['two'] = S + hs + clock_ns() + init(A)+cons_i(1)+resp(B)+cons_r(0)+begin(A)+begin(B) + bytes([10,A,0]) + bytes([10,B,2])
seeds['rev'] = S + hs + clock_ns() + init(B)+cons_i(0)+resp(A)+cons_r(1)+begin(B)+begin(A) + bytes([8,A,0, 9,0,1, 13,A, 12,B, 11,A])
seeds['cookie'] = S + init(A) + bytes([17,0,1|2|4, 18,0,1, 0, 0,0,0,0,0,0,0,0, 19,0, 16,0,A, 17,0,1|2|4])
seeds['cookie2'] = S + init(A) + bytes([18,0,5, 0, 0,0,0,0,0,0,0,0, 19,0x40, 16,0,A, 17,0,1|2|4, 0])
seeds['cookie3'] = S + init(A) + bytes([18,0,5, 0, 0,0,0,0,0,0,0,0, 19,0x40, 16,0,A, 17,0,1|4, 0, 16,0,A, 0,2,0xff, 16,0,A, 17,0,1|2|4,0])
seeds['ss_zero'] = S + bytes([14,B,3]) + init(A) + cons_i(1)
seeds['resp_se'] = S + init(A)+cons_i(1) + bytes([15,3,B]) + resp(B)
seeds['resp_ee'] = S + init(A)+cons_i(1) + bytes([15,2,B]) + resp(B)
seeds['resp_pub'] = S + init(A)+cons_i(1) + bytes([15,1,B]) + resp(B)
seeds['init_es'] = S + bytes([15,2,A]) + init(A)
seeds['init_ss'] = S + bytes([14,A,3]) + init(A)
seeds['rate'] = S + init(A) + bytes([18,0,5, 0, 0,0,0,0,0,0,0,0, 19,0x40, 16,0,A, 17,0,1|2|4, 0, 17,0,1|4,0])
seeds['replay'] = S + init(A)+cons_i(1)+ cons_i(1) + clock_ns() + cons_i(1)
seeds['flood'] = S + init(A)+cons_i(1)+ bytes([0,1]) + init(A) + cons_i(1)
for name, m in [('badstatic', 3), ('lowe', 4), ('mac', 6), ('ts', 7)]:
    seeds['ci_'+name] = S + init(A) + cons_i(1, 0, m | 0x20)
    seeds['cr_'+name] = S + hs[:13] + cons_r(0, 0, m | 0x20)
seeds['crypto'] = S + bytes([0x80,0,32, 0x82,0,100,0,1, 0x83,0,1, 0x81,1,16,32,3, 0x82,1,200,1,0, 0x83,1,0, 0x84,50,0,16,32,3,
   0x85,0,3, 0x86,0,17,0,1,1, 0x86,0,200,0,2,0, 0x87,0,1, 0x88,0,3]+[7]*16+[0, 0x89,0,1,3,200,0,0,2, 0x8a,0,1, 0x8b,0,1,1,
   0x8c,1,0,100,0,20,0,1,2,3,4,5,6,7,8,3]+[9]*24+[0, 0x8c,0,1,100,0,20,0,1,2,3,4,5,6,7,8,3]+[9]*24+[3,0, 0x8d,3,3,0, 0x8d,3,3,1, 0x8d,3,2,2,
   0x8e,7|8,32,32,32,32,3, 0x8f,100,0,100, 0x90, 0x91,0,0,5,0, 0x91,0,5,1, 0x92,1,100,0,0])
seeds['ctr'] = S + bytes(sum(([0x91,0,c,i,i] for i in range(8) for c in range(8)), []))
seeds['fault'] = S + bytes([15,1,A]) + init(A) + bytes([15,2,A]) + init(A) + bytes([15,3,A]) + init(A) + bytes([15,1,A]) + cons_i(1)
seeds['fault_r'] = S + hs[:13] + bytes([15,1,A]) + cons_r(0) + hs[:13] + bytes([15,2,A]) + cons_r(0) + hs[:13] + bytes([15,1|8,A]) + cons_r(0)
seeds['ctr_limit'] = S + bytes(sum(([0x91, 0, 3, 1, d] for d in range(5)), []))
seeds['lookup'] = S + hs + bytes(sum(([23, A, 0, d] for d in (0, 1, 2, 3, 4, 5, 8, 9)), [])) + bytes([24, A, 1, 24, A, 0, 2])
seeds['sg'] = S + bytes([0x93, 1,2,3,4,5,6,7,8, 200,1, 9, 100,1, 3, 0, 3, 100,0,50,0, 3])
seeds['sg_chain'] = S + bytes([0x93, 1,2,3,4,5,6,7,8, 100,1, 9, 0,15, 5, 1, 3, 10,0,200,0,16,0,1,0,2,0])
seeds['remove'] = S + init(A) + cons_i(1, keep=1) + bytes([25, B, 1]) + bytes([20, 0]) + init(A) + cons_i(1)
seeds['remove2'] = S + hs + bytes([8, A, 0, 25, A, 1])
seeds['remove3'] = S + init(A) + bytes([25, A, 0]) + init(B) + cons_i(0)
seeds['rounds'] = S + bytes([0x88,0,3]+[7]*16+[0, 0x8a,0,3, 0x8a,0,3, 0x8b,0,3,1])
for k, v in seeds.items():
    open(os.path.join(out, k), 'wb').write(v)
print(len(seeds), 'seeds')
