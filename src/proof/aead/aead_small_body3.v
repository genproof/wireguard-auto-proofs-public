(* body proof of the small functions, against aead_spec3.aead_G3. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import VST.floyd.VSU.
Require WgNoise.units.Noise WgNoise.units.Cookie WgNoise.units.Counter WgNoise.units.Blake2s WgNoise.units.Chacha WgNoise.units.ChachaBlock WgNoise.units.Poly1305 WgNoise.units.Poly1305Donna32 WgNoise.units.Chacha20poly1305 WgNoise.units.Curve25519 WgNoise.units.Curve25519Fiat32 WgNoise.units.Shim WgNoise.units.Libc WgNoise.units.Malloc.
Require WgNoise.chacha.code WgNoise.chacha_block.code WgNoise.poly1305.code WgNoise.poly1305_donna32.code
        WgNoise.chacha20poly1305.code WgNoise.shim.code.
Require Import WgNoise.proof.libc.spec.
Require Import WgNoise.proof.blake2s.spec_shared.
Require Import WgNoise.proof.prims.prim_api.
Require Import WgNoise.proof.common.wg3_iface.
Require Import WgNoise.proof.aead.aead_spec3.
Require Import WgNoise.proof.aead.aead_cce.
Require Import WgNoise.proof.aead.aead_bytes.

Local Open Scope Z_scope.

Lemma as3_xor_byte (x y: byte) :
  Int.zero_ext 8 (Int.xor (Int.repr (Byte.unsigned x)) (Int.repr (Byte.unsigned y))) =
  Int.repr (Byte.unsigned (Byte.xor x y)).
Proof.
  apply Int.same_bits_eq; intros j Hj.
  rewrite Int.bits_zero_ext by lia. rewrite !Int.testbit_repr by lia.
  change (Z.testbit (Byte.unsigned (Byte.xor x y)) j) with (Byte.testbit (Byte.xor x y) j).
  destruct (zlt j 8).
  - rewrite Int.bits_xor by lia. rewrite !Int.testbit_repr by lia.
    rewrite Byte.bits_xor by (change Byte.zwordsize with 8; lia). reflexivity.
  - rewrite Byte.bits_above by (change Byte.zwordsize with 8; lia). reflexivity.
Qed.

Lemma as3_xor_app (a1 a2 b1 b2: list byte) :
  length a1 = length b1 -> xor_bytes (a1 ++ a2) (b1 ++ b2) = xor_bytes a1 b1 ++ xor_bytes a2 b2.
Proof.
  revert b1; induction a1; intros [|y b1] Hl; simpl in *; try discriminate; auto.
  unfold xor_bytes in *. simpl. f_equal. apply IHa1. lia.
Qed.

Lemma as3_Zlength_xor_sub (a b: list byte) i :
  0 <= i <= Zlength a -> Zlength a = Zlength b -> Zlength (xor_bytes (sublist 0 i a) (sublist 0 i b)) = i.
Proof.
  intros H1 H2. unfold xor_bytes. rewrite Zlength_map, !Zlength_correct, combine_length.
  rewrite Nat2Z.inj_min, <- !Zlength_correct, !Zlength_sublist by lia. lia.
Qed.

Lemma as3_upd_prefix (l: list val) v k :
  0 < k -> upd_Znth (Zlength l) (l ++ Zrepeat Vundef k) v = (l ++ [v]) ++ Zrepeat Vundef (k - 1).
Proof.
  intros Hk. rewrite upd_Znth_app2 by (rewrite Zlength_Zrepeat; lia). rewrite Z.sub_diag.
  replace (Zrepeat Vundef k) with (Vundef :: Zrepeat Vundef (k - 1)).
  - rewrite upd_Znth0. rewrite <- app_assoc. reflexivity.
  - unfold Zrepeat. replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) by lia. reflexivity.
Qed.

Lemma as3_xor_step (a b: list byte) i :
  0 <= i < Zlength a -> Zlength a = Zlength b ->
  upd_Znth i (map Vubyte (xor_bytes (sublist 0 i a) (sublist 0 i b)) ++ Zrepeat Vundef (Zlength a - i))
    (Vint (Int.zero_ext 8 (Int.xor (Int.repr (Byte.unsigned (Znth i a))) (Int.repr (Byte.unsigned (Znth i b)))))) =
  map Vubyte (xor_bytes (sublist 0 (i + 1) a) (sublist 0 (i + 1) b)) ++ Zrepeat Vundef (Zlength a - (i + 1)).
Proof.
  intros H1 H2. rewrite as3_xor_byte.
  pose proof (as3_upd_prefix (map Vubyte (xor_bytes (sublist 0 i a) (sublist 0 i b)))
                (Vubyte (Byte.xor (Znth i a) (Znth i b))) (Zlength a - i) ltac:(lia)) as E.
  rewrite Zlength_map, as3_Zlength_xor_sub in E by lia.
  change (Vint (Int.repr (Byte.unsigned (Byte.xor (Znth i a) (Znth i b))))) with (Vubyte (Byte.xor (Znth i a) (Znth i b))).
  rewrite E.
  rewrite (sublist_split 0 i (i + 1) a) by lia. rewrite (sublist_split 0 i (i + 1) b) by lia.
  rewrite !sublist_len_1 by lia. rewrite as3_xor_app.
  - rewrite map_app. f_equal. f_equal. lia.
  - rewrite <- !ZtoNat_Zlength, !Zlength_sublist by lia. reflexivity.
Qed.

(* A byte array cut in three consecutive pieces (prefix, middle, rest), at addresses p, p+i and p+i+j. *)
Lemma cx3_split3 {cs: compspecs} sh n i j (v: list val) p :
  0 <= i -> 0 <= j -> i + j <= n -> Zlength v = n -> field_compatible (tarray tuchar n) [] p ->
  data_at sh (tarray tuchar n) v p =
  (data_at sh (tarray tuchar i) (sublist 0 i v) p *
   data_at sh (tarray tuchar j) (sublist i (i + j) v) (offset_val i p) *
   data_at sh (tarray tuchar (n - (i + j))) (sublist (i + j) n v) (offset_val (i + j) p))%logic.
Proof.
  intros. unfold tarray. rewrite (split3_data_at_Tarray_tuchar sh n i (i + j)) by lia.
  fold (tarray tuchar n). rewrite !arr_field_address0 by (auto; lia).
  change (sizeof tuchar) with 1. rewrite !Z.mul_1_l. replace (i + j - i) with j by lia. reflexivity.
Qed.

(* p + l for an unsigned l, as Clight computes it *)
Lemma cx3_add_ptr_uint {cs: compspecs} p k l :
  isptr p -> 0 <= l <= Int.max_unsigned ->
  force_val (sem_binary_operation' Oadd (tptr tuchar) tuint (offset_val k p) (Vint (Int.repr l))) =
  offset_val (k + l) p.
Proof.
  intros Hp Hl. destruct p; try contradiction. simpl.
  f_equal. rewrite Ptrofs.add_assoc. f_equal. unfold Ptrofs.of_intu, Ptrofs.of_int.
  rewrite Int.unsigned_repr by auto. rewrite Ptrofs.mul_commut, Ptrofs.mul_one. rewrite Ptrofs.add_unsigned.
  apply Ptrofs.eqm_samerepr. apply Ptrofs.eqm_add; apply Ptrofs.eqm_sym; apply Ptrofs.eqm_unsigned_repr.
Qed.

(* One byte of a group xored into a buffer of m cells (the group buffer l[8], or a group of dst). *)
Lemma cx3_xor_step (A B: list byte) i m :
  0 <= i < Zlength A -> Zlength A = Zlength B -> i < m ->
  upd_Znth i (map Vubyte (xor_bytes (sublist 0 i A) (sublist 0 i B)) ++ Zrepeat Vundef (m - i))
    (Vint (Int.zero_ext 8 (Int.xor (Int.repr (Byte.unsigned (Znth i A))) (Int.repr (Byte.unsigned (Znth i B)))))) =
  map Vubyte (xor_bytes (sublist 0 (i + 1) A) (sublist 0 (i + 1) B)) ++ Zrepeat Vundef (m - (i + 1)).
Proof.
  intros H1 H2 H3. rewrite as3_xor_byte.
  pose proof (as3_upd_prefix (map Vubyte (xor_bytes (sublist 0 i A) (sublist 0 i B)))
                (Vubyte (Byte.xor (Znth i A) (Znth i B))) (m - i) ltac:(lia)) as E.
  rewrite Zlength_map, as3_Zlength_xor_sub in E by lia.
  change (Vint (Int.repr (Byte.unsigned (Byte.xor (Znth i A) (Znth i B))))) with (Vubyte (Byte.xor (Znth i A) (Znth i B))).
  rewrite E.
  rewrite (sublist_split 0 i (i + 1) A) by lia. rewrite (sublist_split 0 i (i + 1) B) by lia.
  rewrite !sublist_len_1 by lia. rewrite as3_xor_app.
  - rewrite map_app. f_equal. f_equal. lia.
  - rewrite <- !ZtoNat_Zlength, !Zlength_sublist by lia. reflexivity.
Qed.

Lemma cx3_Zlength_xor (x y: list byte) : Zlength x = Zlength y -> Zlength (xor_bytes x y) = Zlength x.
Proof.
  intros H. unfold xor_bytes. rewrite Zlength_map, !Zlength_correct, combine_length.
  rewrite Nat2Z.inj_min, <- !Zlength_correct. lia.
Qed.

(* the xor of the first k + n bytes: the first k, then the group of n *)
Lemma cx3_xor_sub_split (a b: list byte) k n :
  0 <= k -> 0 <= n -> k + n <= Zlength a -> Zlength a = Zlength b ->
  xor_bytes (sublist 0 (k + n) a) (sublist 0 (k + n) b) =
  xor_bytes (sublist 0 k a) (sublist 0 k b) ++ xor_bytes (sublist k (k + n) a) (sublist k (k + n) b).
Proof.
  intros. rewrite (sublist_split 0 k (k + n) a) by lia. rewrite (sublist_split 0 k (k + n) b) by lia.
  apply as3_xor_app. rewrite <- !ZtoNat_Zlength, !Zlength_sublist by lia. reflexivity.
Qed.

Section ShimBodies.
#[local] Existing Instance Shim.CS.

(* The body of __crypto_xor (x86_64's groups of 8, 4 and 2 bytes, then a last byte) calls no function, so it is
   proved once in the empty context; body___crypto_xor3 (below) and the callee-only context of
   chacha_stream_ctx.v take it from here. *)
Lemma body___crypto_xor_nil :
  @semax_body (QPvarspecs Shim.qp) nil Shim.CS WgNoise.shim.code.f___crypto_xor __crypto_xor_spec.
Proof.
  start_function.
  set (N := Zlength a) in *.
  assert_PROP (isptr dst /\ isptr p1 /\ isptr p2 /\ field_compatible (tarray tuchar N) [] dst /\
               field_compatible (tarray tuchar N) [] p1 /\ field_compatible (tarray tuchar N) [] p2)
    as PF by entailer!.
  destruct PF as (Pd & Pp1 & Pp2 & Fd & Fp1 & Fp2).
  forward_loop
    (EX n: Z, EX k: Z,
      PROP (n = 8 \/ n = 4 \/ n = 2 \/ n = 1; 0 <= k <= N; n = 8 \/ N - k < 2 * n)
      LOCAL (lvar WgNoise.shim.code._l (tarray tuchar 8) v_l; temp WgNoise.shim.code._dst (offset_val k dst);
             temp WgNoise.shim.code._src1 (offset_val k p1); temp WgNoise.shim.code._src2 (offset_val k p2);
             temp WgNoise.shim.code._len (Vint (Int.repr (N - k))); temp WgNoise.shim.code._n (Vint (Int.repr n)))
      SEP (data_at_ Tsh (tarray tuchar 8) v_l;
           data_at dsh (tarray tuchar N)
             (map Vubyte (xor_bytes (sublist 0 k a) (sublist 0 k b)) ++ Zrepeat Vundef (N - k)) dst;
           data_at sh1 (tarray tuchar N) (map Vubyte a) p1;
           data_at sh2 (tarray tuchar N) (map Vubyte b) p2))
  continue:
    (EX n: Z, EX k: Z,
      PROP (n = 8 \/ n = 4 \/ n = 2; 0 <= k <= N; N - k < n)
      LOCAL (lvar WgNoise.shim.code._l (tarray tuchar 8) v_l; temp WgNoise.shim.code._dst (offset_val k dst);
             temp WgNoise.shim.code._src1 (offset_val k p1); temp WgNoise.shim.code._src2 (offset_val k p2);
             temp WgNoise.shim.code._len (Vint (Int.repr (N - k))); temp WgNoise.shim.code._n (Vint (Int.repr n)))
      SEP (data_at_ Tsh (tarray tuchar 8) v_l;
           data_at dsh (tarray tuchar N)
             (map Vubyte (xor_bytes (sublist 0 k a) (sublist 0 k b)) ++ Zrepeat Vundef (N - k)) dst;
           data_at sh1 (tarray tuchar N) (map Vubyte a) p1;
           data_at sh2 (tarray tuchar N) (map Vubyte b) p2))
  break:
    (EX k: Z,
      PROP (0 <= k <= N; N - k < 2)
      LOCAL (lvar WgNoise.shim.code._l (tarray tuchar 8) v_l; temp WgNoise.shim.code._dst (offset_val k dst);
             temp WgNoise.shim.code._src1 (offset_val k p1); temp WgNoise.shim.code._src2 (offset_val k p2);
             temp WgNoise.shim.code._len (Vint (Int.repr (N - k))))
      SEP (data_at_ Tsh (tarray tuchar 8) v_l;
           data_at dsh (tarray tuchar N)
             (map Vubyte (xor_bytes (sublist 0 k a) (sublist 0 k b)) ++ Zrepeat Vundef (N - k)) dst;
           data_at sh1 (tarray tuchar N) (map Vubyte a) p1;
           data_at sh2 (tarray tuchar N) (map Vubyte b) p2)).
  { forward. Exists 8 0. entailer!.
    rewrite data_at__tarray, app_nil_l. apply derives_refl. }
  { Intros n k.
    forward_if.
    2: { forward. Exists k. entailer!. }
    forward_while
      (EX k: Z,
        PROP (0 <= k <= N; n = 8 \/ N - k < 2 * n)
        LOCAL (lvar WgNoise.shim.code._l (tarray tuchar 8) v_l; temp WgNoise.shim.code._dst (offset_val k dst);
               temp WgNoise.shim.code._src1 (offset_val k p1); temp WgNoise.shim.code._src2 (offset_val k p2);
               temp WgNoise.shim.code._len (Vint (Int.repr (N - k))); temp WgNoise.shim.code._n (Vint (Int.repr n)))
        SEP (data_at_ Tsh (tarray tuchar 8) v_l;
             data_at dsh (tarray tuchar N)
               (map Vubyte (xor_bytes (sublist 0 k a) (sublist 0 k b)) ++ Zrepeat Vundef (N - k)) dst;
             data_at sh1 (tarray tuchar N) (map Vubyte a) p1;
             data_at sh2 (tarray tuchar N) (map Vubyte b) p2)).
    { Exists k. entailer!. }
    { entailer!. }
    { clear k H2 H3. rename k0 into k.
      assert (Hn: 0 <= n <= 8) by lia.
      pose proof (as3_Zlength_xor_sub a b k ltac:(lia) ltac:(lia)) as Lk.
      rewrite (cx3_split3 dsh N k n _ dst) by (auto; try lia; list_solve).
      rewrite (cx3_split3 sh1 N k n _ p1) by (auto; try lia; list_solve).
      rewrite (cx3_split3 sh2 N k n _ p2) by (auto; try lia; list_solve).
      replace (sublist k (k + n) (map Vubyte (xor_bytes (sublist 0 k a) (sublist 0 k b)) ++ Zrepeat Vundef (N - k)))
        with (Zrepeat Vundef n) by list_solve.
      rewrite !sublist_map.
      assert (LA: Zlength (sublist k (k + n) a) = n) by list_solve.
      assert (LB: Zlength (sublist k (k + n) b) = n) by list_solve.
      replace (sublist 0 k (map Vubyte (xor_bytes (sublist 0 k a) (sublist 0 k b)) ++ Zrepeat Vundef (N - k)))
        with (map Vubyte (xor_bytes (sublist 0 k a) (sublist 0 k b))) by list_solve.
      replace (sublist (k + n) N (map Vubyte (xor_bytes (sublist 0 k a) (sublist 0 k b)) ++ Zrepeat Vundef (N - k)))
        with (Zrepeat Vundef (N - (k + n))) by list_solve.
      assert (EXk: xor_bytes (sublist 0 (k + n) a) (sublist 0 (k + n) b) =
                  xor_bytes (sublist 0 k a) (sublist 0 k b) ++ xor_bytes (sublist k (k + n) a) (sublist k (k + n) b))
        by (apply cx3_xor_sub_split; lia).
      remember (sublist k (k + n) a) as A eqn:HA0. remember (sublist k (k + n) b) as B eqn:HB0.
      (* kept as conjunctions, so that entailer! does not substitute them back *)
      assert (HA: A = sublist k (k + n) a /\ True) by auto. assert (HB: B = sublist k (k + n) b /\ True) by auto.
      clear HA0 HB0.
      Intros.
      freeze FR := (data_at dsh (tarray tuchar k) _ dst) (data_at dsh (tarray tuchar (N - (k + n))) _ _)
                   (data_at sh1 (tarray tuchar k) _ p1) (data_at sh1 (tarray tuchar (N - (k + n))) _ _)
                   (data_at sh2 (tarray tuchar k) _ p2) (data_at sh2 (tarray tuchar (N - (k + n))) _ _).
      forward_for_simple_bound n
        (EX i: Z,
          PROP ()
          LOCAL (lvar WgNoise.shim.code._l (tarray tuchar 8) v_l; temp WgNoise.shim.code._dst (offset_val k dst);
                 temp WgNoise.shim.code._src1 (offset_val k p1); temp WgNoise.shim.code._src2 (offset_val k p2);
                 temp WgNoise.shim.code._len (Vint (Int.repr (N - k))); temp WgNoise.shim.code._n (Vint (Int.repr n)))
          SEP (data_at Tsh (tarray tuchar 8)
                 (map Vubyte (xor_bytes (sublist 0 i A) (sublist 0 i B)) ++ Zrepeat Vundef (8 - i)) v_l;
               data_at dsh (tarray tuchar n) (Zrepeat Vundef n) (offset_val k dst);
               data_at sh1 (tarray tuchar n) (map Vubyte A) (offset_val k p1);
               data_at sh2 (tarray tuchar n) (map Vubyte B) (offset_val k p2);
               FRZL FR)).
      { entailer!. }
      { forward. 1: (entailer!; rewrite ?Znth_map by lia; simpl; pose proof (Byte.unsigned_range_2 (Znth i A)); rewrite ?Int.unsigned_repr by rep_lia; rep_lia).
        forward. 1: (entailer!; rewrite ?Znth_map by lia; simpl; pose proof (Byte.unsigned_range_2 (Znth i B)); rewrite ?Int.unsigned_repr by rep_lia; rep_lia).
        rewrite !Znth_map by lia.
        forward.
        entailer!. rewrite cx3_xor_step by lia. apply derives_refl. }
      rewrite !sublist_same by lia.
      assert (LX: Zlength (xor_bytes A B) = n) by (rewrite cx3_Zlength_xor; lia).
      forward_for_simple_bound n
        (EX i: Z,
          PROP ()
          LOCAL (lvar WgNoise.shim.code._l (tarray tuchar 8) v_l; temp WgNoise.shim.code._dst (offset_val k dst);
                 temp WgNoise.shim.code._src1 (offset_val k p1); temp WgNoise.shim.code._src2 (offset_val k p2);
                 temp WgNoise.shim.code._len (Vint (Int.repr (N - k))); temp WgNoise.shim.code._n (Vint (Int.repr n)))
          SEP (data_at Tsh (tarray tuchar 8) (map Vubyte (xor_bytes A B) ++ Zrepeat Vundef (8 - n)) v_l;
               data_at dsh (tarray tuchar n)
                 (sublist 0 i (map Vubyte (xor_bytes A B)) ++ Zrepeat Vundef (n - i)) (offset_val k dst);
               data_at sh1 (tarray tuchar n) (map Vubyte A) (offset_val k p1);
               data_at sh2 (tarray tuchar n) (map Vubyte B) (offset_val k p2);
               FRZL FR)).
      { entailer!. rewrite sublist_nil, app_nil_l. apply derives_refl. }
      { forward.
        { entailer!. rewrite Znth_app1 by list_solve. rewrite Znth_map by lia. simpl.
          pose proof (Byte.unsigned_range_2 (Znth i (xor_bytes A B))). rewrite ?Int.unsigned_repr by rep_lia; rep_lia. }
        forward.
        entailer!. apply derives_refl'. f_equal. list_solve. }
      forward. forward. forward. forward.
      rewrite !cx3_add_ptr_uint by (auto; lia). rewrite sub_repr.
      Exists (k + n). thaw FR.
      sep_apply (data_at_data_at_ Tsh (tarray tuchar 8)).
      rewrite (cx3_split3 dsh N k n _ dst) by (auto; try lia; list_solve).
      rewrite (cx3_split3 sh1 N k n (map Vubyte a) p1) by (auto; try lia; list_solve).
      rewrite (cx3_split3 sh2 N k n (map Vubyte b) p2) by (auto; try lia; list_solve).
      rewrite EXk.
      destruct HA as [HA _]; destruct HB as [HB _].
      rewrite !sublist_map. rewrite <- HA, <- HB.
      rewrite (sublist_same 0 n (xor_bytes A B)), Z.sub_diag, Zrepeat_0, app_nil_r by lia.
      set (X0 := xor_bytes (sublist 0 k a) (sublist 0 k b)) in *.
      set (X1 := xor_bytes A B) in *.
      replace (sublist 0 k (map Vubyte (X0 ++ X1) ++ Zrepeat Vundef (N - (k + n)))) with (map Vubyte X0)
        by list_solve.
      replace (sublist k (k + n) (map Vubyte (X0 ++ X1) ++ Zrepeat Vundef (N - (k + n)))) with (map Vubyte X1)
        by list_solve.
      replace (sublist (k + n) N (map Vubyte (X0 ++ X1) ++ Zrepeat Vundef (N - (k + n))))
        with (Zrepeat Vundef (N - (k + n))) by list_solve.
      replace (N - k - n) with (N - (k + n)) by lia.
      entailer!. }
    forward. Exists n k0. entailer!. }
  { Intros n k. forward. Exists (n / 2) k.
    destruct H1 as [-> | [-> | ->]]; entailer!. }
  Intros k.
  forward_if.
  - assert (Hk: N - k = 1) by lia.
    pose proof (as3_Zlength_xor_sub a b k ltac:(lia) ltac:(lia)) as Lk.
    rewrite (cx3_split3 dsh N k 1 _ dst) by (auto; try lia; list_solve).
    rewrite (cx3_split3 sh1 N k 1 _ p1) by (auto; try lia; list_solve).
    rewrite (cx3_split3 sh2 N k 1 _ p2) by (auto; try lia; list_solve).
    replace (sublist k (k + 1) (map Vubyte a)) with [Vubyte (Znth k a)] by list_solve.
    replace (sublist k (k + 1) (map Vubyte b)) with [Vubyte (Znth k b)] by list_solve.
    replace (sublist k (k + 1) (map Vubyte (xor_bytes (sublist 0 k a) (sublist 0 k b)) ++ Zrepeat Vundef (N - k)))
      with [Vundef] by (rewrite Hk; list_solve).
    Intros.
    forward. 1: (entailer!; simpl; pose proof (Byte.unsigned_range_2 (Znth k a)); rep_lia).
    forward. 1: (entailer!; simpl; pose proof (Byte.unsigned_range_2 (Znth k b)); rep_lia).
    forward.
    assert (E: xor_bytes a b = xor_bytes (sublist 0 k a) (sublist 0 k b) ++ [Byte.xor (Znth k a) (Znth k b)]).
    { rewrite <- (sublist_same 0 N a) at 1 by lia. rewrite <- (sublist_same 0 N b) at 1 by lia.
      replace N with (k + 1) by lia. rewrite cx3_xor_sub_split by lia. rewrite !sublist_len_1 by lia. reflexivity. }
    rewrite as3_xor_byte. rewrite E.
    rewrite (cx3_split3 dsh N k 1 (map Vubyte _) dst) by (auto; try lia; list_solve).
    rewrite (cx3_split3 sh1 N k 1 (map Vubyte a) p1) by (auto; try lia; list_solve).
    rewrite (cx3_split3 sh2 N k 1 (map Vubyte b) p2) by (auto; try lia; list_solve).
    replace (sublist k (k + 1) (map Vubyte a)) with [Vubyte (Znth k a)] by list_solve.
    replace (sublist k (k + 1) (map Vubyte b)) with [Vubyte (Znth k b)] by list_solve.
    entailer!.
    fold (Vubyte (Byte.xor (Znth k a) (Znth k b))).
    repeat apply sepcon_derives; apply derives_refl'; f_equal; list_solve.
  - forward.
    assert (k = N) by lia. subst k. rewrite Z.sub_diag, Zrepeat_0, app_nil_r.
    rewrite !sublist_same by lia. entailer!.
Qed.

Lemma body___crypto_xor3 :
  @semax_body (QPvarspecs Shim.qp) (aead_imports3 Shim.CS ++ aead_G3) Shim.CS
    WgNoise.shim.code.f___crypto_xor __crypto_xor_spec.
Proof.
  apply (semax_body_subsumption _ _ _ _ _ _ _ body___crypto_xor_nil).
  apply VST.veric.semax_prog.func_tycontext_sub.
  - apply incl_refl.
  - intros x Hx; inversion Hx.
  - apply list_norepet_NoDup; apply compute_list_norepet_e; vm_compute; reflexivity.
Qed.

End ShimBodies.

Section ChachaBodies.
#[local] Existing Instance Chacha.CS.

Lemma body_crypto_xor_cpy3 :
  @semax_body (QPvarspecs Chacha.qp) (aead_imports3 Chacha.CS ++ aead_G3) Chacha.CS
    WgNoise.chacha.code.f_crypto_xor_cpy crypto_xor_cpy_spec.
Proof.
  start_function.
  forward_call (dsh, dst, sh1, p1, a, sh2, p2, b).
  { rewrite !(@aead_data_at_tuchar_cs Chacha.CS Shim.CS), (@aead_data_at__tuchar_cs Chacha.CS Shim.CS). cancel. }
  entailer!. rewrite !(@aead_data_at_tuchar_cs Shim.CS Chacha.CS). cancel.
Qed.

End ChachaBodies.

Lemma as3_rol (w: int) s : 0 <= s < 32 ->
  Int.or (Int.shl w (Int.repr (Z.land s 31))) (Int.shru w (Int.repr (Z.land (- s) 31))) = Int.rol w (Int.repr s).
Proof.
  intros Hs. change 31 with (Z.ones 5). rewrite !Z.land_ones by lia. change (2 ^ 5) with 32.
  destruct (Z.eq_dec s 0) as [-> | Hs0].
  - change (0 mod 32) with 0. change (- 0 mod 32) with 0.
    rewrite Int.shl_zero, Int.shru_zero, Int.or_idem, Int.rol_zero. reflexivity.
  - rewrite Z.mod_small by lia.
    replace (- s mod 32) with (32 - s) by (rewrite <- (Z_mod_plus_full (- s) 1 32); rewrite Z.mod_small; lia).
    apply Int.same_bits_eq; intros j Hj. change Int.zwordsize with 32 in *.
    rewrite Int.bits_or, Int.bits_shl, Int.bits_shru, Int.bits_rol by (change Int.zwordsize with 32; lia).
    change Int.zwordsize with 32.
    rewrite !Int.unsigned_repr by rep_lia.
    destruct (zlt j s).
    + rewrite zlt_true by lia. simpl. f_equal.
      rewrite <- (Z_mod_plus_full (j - s) 1 32). rewrite Z.mod_small; lia.
    + rewrite zlt_false by lia. rewrite orb_false_r. f_equal. rewrite Z.mod_small; lia.
Qed.

Lemma as3_split3 {cs: compspecs} sh n i j (v: list val) p :
  0 <= i -> 0 <= j -> i + j <= n -> Zlength v = n -> field_compatible (tarray tuchar n) [] p ->
  data_at sh (tarray tuchar n) v p =
  (data_at sh (tarray tuchar i) (sublist 0 i v) p *
   data_at sh (tarray tuchar j) (sublist i (i + j) v) (offset_val i p) *
   data_at sh (tarray tuchar (n - (i + j))) (sublist (i + j) n v) (offset_val (i + j) p))%logic.
Proof.
  intros. unfold tarray. rewrite (split3_data_at_Tarray_tuchar sh n i (i + j)) by lia.
  fold (tarray tuchar n). rewrite !arr_field_address0 by (auto; lia).
  change (sizeof tuchar) with 1. rewrite !Z.mul_1_l. replace (i + j - i) with j by lia. reflexivity.
Qed.

Lemma as3_byte_of (x: int) : Vint (Int.zero_ext 8 x) = Vubyte (Byte.repr (Int.unsigned x)).
Proof.
  unfold Vubyte. f_equal. rewrite <- (Int.repr_unsigned (Int.zero_ext 8 x)).
  rewrite Int.zero_ext_mod by (cbn; lia). rewrite Byte.unsigned_repr_eq. reflexivity.
Qed.

Lemma as3_shru_unsigned (v: int) k : 0 <= k < 32 ->
  Int.unsigned (Int.shru v (Int.repr k)) = Z.shiftr (Int.unsigned v) k.
Proof.
  intros Hk. unfold Int.shru. rewrite (Int.unsigned_repr k) by rep_lia.
  pose proof (Int.unsigned_range_2 v).
  rewrite Z.shiftr_div_pow2 by lia.
  assert (0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  assert (Int.unsigned v / 2 ^ k <= Int.unsigned v) by (apply Z.div_le_upper_bound; nia).
  assert (0 <= Int.unsigned v / 2 ^ k) by (apply Z.div_pos; lia).
  rewrite Int.unsigned_repr; rep_lia.
Qed.

Lemma as3_upd4 {A} {d: Inhabitant A} (l: list A) a b c e :
  Zlength l = 4 -> upd_Znth 3 (upd_Znth 2 (upd_Znth 1 (upd_Znth 0 l a) b) c) e = [a; b; c; e].
Proof.
  intros Hl. destruct l as [|x0 [|x1 [|x2 [|x3 [|x4 l]]]]];
    try (exfalso; rewrite ?Zlength_cons, ?Zlength_nil in Hl; try pose proof (Zlength_nonneg l); lia).
  reflexivity.
Qed.

Section ChachaBlockBodies.
#[local] Existing Instance ChachaBlock.CS.

Lemma body_rol32_3 :
  @semax_body (QPvarspecs ChachaBlock.qp) (aead_imports3 ChachaBlock.CS ++ aead_G3) ChachaBlock.CS
    WgNoise.chacha_block.code.f_rol32 rol32_spec.
Proof.
  start_function.
  forward.
  - entailer!. change 31 with (Z.ones 5). rewrite !Z.land_ones by lia. change (2 ^ 5) with 32.
    change (Int.unsigned Int.iwordsize) with 32.
    pose proof (Z.mod_pos_bound s 32). pose proof (Z.mod_pos_bound (- s) 32).
    rewrite !Int.unsigned_repr by rep_lia. lia.
  - entailer!. rewrite as3_rol by lia. reflexivity.
Qed.

Lemma body_put_unaligned_le32_3 :
  @semax_body (QPvarspecs ChachaBlock.qp) (aead_imports3 ChachaBlock.CS ++ aead_G3) ChachaBlock.CS
    WgNoise.chacha_block.code.f_put_unaligned_le32 put_unaligned_le32_spec.
Proof.
  start_function.
  assert_PROP (field_compatible (tarray tuchar (Zlength old)) [] p) by entailer!.
  rewrite (as3_split3 sh (Zlength old) i 4 old p) by (auto; lia). Intros.
  forward. forward. forward. forward. forward.
  rewrite !Int.zero_ext_idem by lia. rewrite !as3_byte_of, !as3_shru_unsigned by lia.
  rewrite as3_upd4 by list_solve.
  entailer!.
  rewrite (as3_split3 sh (Zlength old) i 4 _ p) by (auto; list_solve).
  autorewrite with sublist.
  apply sepcon_derives; [apply sepcon_derives; [apply derives_refl | ] | ]; apply derives_refl'; f_equal; list_solve.
Qed.

Lemma body_chacha_zeroize_state3 :
  @semax_body (QPvarspecs ChachaBlock.qp) (aead_imports3 ChachaBlock.CS ++ aead_G3) ChachaBlock.CS
    WgNoise.chacha_block.code.f_chacha_zeroize_state chacha_zeroize_state_spec.
Proof.
  start_function.
  assert_PROP (field_compatible t_chacha_state [] state) as FC by entailer!.
  forward_call (sh, state, 64).
  { rewrite data_at__memory_block, prop_true_andp by auto. change (sizeof t_chacha_state) with 64.
    rewrite memory_block_data_at__tarray_tuchar_eq by rep_lia. cancel. }
  entailer!. sep_apply data_at_data_at_. rewrite <- memory_block_data_at__tarray_tuchar_eq by rep_lia.
  rewrite <- (memory_block_data_at_ sh t_chacha_state state FC). change (sizeof t_chacha_state) with 64. cancel.
Qed.

End ChachaBlockBodies.

Lemma as3_byte_bits a b : (forall j, 0 <= j < 8 -> Z.testbit a j = Z.testbit b j) -> Byte.repr a = Byte.repr b.
Proof.
  intros H. apply Byte.same_bits_eq; intros j Hj. change Byte.zwordsize with 8 in Hj.
  rewrite !Byte.testbit_repr by (change Byte.zwordsize with 8; lia). apply H; lia.
Qed.

Lemma as3_le64 v : 0 <= v -> le64_bytes v = le32_bytes (Int.repr v) ++ le32_bytes (Int.repr (Z.shiftr v 32)).
Proof.
  intros Hv. unfold le64_bytes, le32_bytes. cbn [le_bytes app].
  rewrite !Int.unsigned_repr_eq. change Int.modulus with (2 ^ 32). change 256 with (2 ^ 8).
  repeat (apply (f_equal2 (@cons byte));
    [ apply as3_byte_bits; intros j Hj;
      repeat first [ rewrite Z.shiftr_spec by lia | rewrite Z.div_pow2_bits by lia
                   | rewrite Z.mod_pow2_bits_low by lia ];
      f_equal; lia | ]).
  reflexivity.
Qed.

Lemma as3_loword_shru v : 0 <= v <= Int64.max_unsigned ->
  Int64.loword (Int64.shru (Int64.repr v) (Int64.repr 32)) = Int.repr (Z.shiftr v 32).
Proof.
  intros Hv. unfold Int64.loword, Int64.shru.
  rewrite (Int64.unsigned_repr v), (Int64.unsigned_repr 32) by rep_lia.
  rewrite Z.shiftr_div_pow2 by lia.
  assert (v / 2 ^ 32 <= v) by (apply Z.div_le_upper_bound; lia).
  assert (0 <= v / 2 ^ 32) by (apply Z.div_pos; lia).
  rewrite Int64.unsigned_repr by rep_lia. reflexivity.
Qed.

Section AeadBodies.
#[local] Existing Instance Chacha20poly1305.CS.

(* simpl on Int64.shru' of a symbolic value runs away (check_vl_eq_args of forward_call) *)
Local Arguments Int64.shru : simpl never.
Local Opaque Int64.shru.
Local Arguments le64_bytes : simpl never.
Local Arguments le32_bytes : simpl never.

Lemma body_put_unaligned_le64_3 :
  @semax_body (QPvarspecs Chacha20poly1305.qp) (aead_imports3 Chacha20poly1305.CS ++ aead_G3) Chacha20poly1305.CS
    WgNoise.chacha20poly1305.code.f_put_unaligned_le64 put_unaligned_le64_spec.
Proof.
  start_function.
  assert_PROP (field_compatible (tarray tuchar (Zlength old)) [] p) as FC by entailer!.
  rewrite (as3_split3 sh (Zlength old) i 8 old p) by (auto; lia). Intros.
  assert (Hmid: Zlength (sublist i (i + 8) old) = 8) by list_solve.
  remember (offset_val i p) as q.
  assert (Hq: q = offset_val i p /\ True) by auto. clear Heqq.
  forget (sublist i (i + 8) old) as mid.
  replace (data_at sh (tarray tuchar 8) mid q) with (data_at sh (tarray tuchar (Zlength mid)) mid q)
    by (rewrite Hmid; reflexivity).
  assert_PROP (isptr q) as Pq by entailer!.
  forward_call (Int.repr v, sh, q, 0, mid).
  { entailer!. destruct q; try contradiction. simpl.
    rewrite Int64.Z_mod_modulus_eq, Z.mod_small by rep_lia. rewrite ?Ptrofs.add_zero. reflexivity. }
  remember (sublist 0 0 mid ++ map Vubyte (le32_bytes (Int.repr v)) ++ sublist (0 + 4) (Zlength mid) mid) as mid1.
  assert (Hl: Zlength mid1 = Zlength mid) by (subst mid1; unfold le32_bytes; list_solve).
  assert (Hm1: mid1 = map Vubyte (le32_bytes (Int.repr v)) ++ sublist 4 8 mid /\ True)
    by (subst mid1; split; auto; rewrite Hmid; list_solve).
  clear Heqmid1. rewrite <- Hl.
  forward_call (Int64.loword (Int64.shru (Int64.repr v) (Int64.repr 32)), sh, q, 4, mid1).
  entailer!.
  destruct Hq as [Hq _]; destruct Hm1 as [Hm1 _]; subst q mid1.
  match goal with |- _ |-- data_at _ _ (?A ++ ?L) _ =>
    replace L with (map Vubyte (le64_bytes v) ++ sublist (i + 8) (Zlength old) old) by reflexivity end.
  rewrite as3_loword_shru by lia. rewrite (as3_le64 v) by lia. rewrite map_app.
  rewrite (as3_split3 sh (Zlength old) i 8 _ p) by (auto; unfold le32_bytes; list_solve).
  unfold le32_bytes.
  autorewrite with sublist.
  replace (Z.succ (Z.succ (Z.succ (Z.succ 0))) + (8 - 4)) with 8 by lia.
  match goal with |- _ |-- _ * data_at _ _ (sublist 0 8 ?M) _ * data_at _ _ (sublist (i + 8) (Zlength old) ?N) _ =>
    replace (sublist 0 8 M) with M by list_solve;
    replace (sublist (i + 8) (Zlength old) N) with (sublist (i + 8) (Zlength old) old) by list_solve end.
  cancel.
Qed.

Lemma body_chacha_init_consts3 :
  @semax_body (QPvarspecs Chacha20poly1305.qp) (aead_imports3 Chacha20poly1305.CS ++ aead_G3) Chacha20poly1305.CS
    WgNoise.chacha20poly1305.code.f_chacha_init_consts chacha_init_consts_spec.
Proof.
  start_function.
  forward. forward. forward. forward.
  entailer!. apply derives_refl'. f_equal. unfold chacha_consts. list_solve.
Qed.

Lemma body_chacha_init3 :
  @semax_body (QPvarspecs Chacha20poly1305.qp) (aead_imports3 Chacha20poly1305.CS ++ aead_G3) Chacha20poly1305.CS
    WgNoise.chacha20poly1305.code.f_chacha_init chacha_init_spec.
Proof.
  start_function.
  rewrite data_at__eq. change (default_val t_chacha_state) with (Zrepeat Vundef 16).
  forward_call (sh, state, Zrepeat Vundef 16).
  forward. forward. forward. forward. forward. forward. forward. forward.
  forward. forward. forward. forward. forward. forward. forward. forward.
  assert_PROP (isptr ivp) as Piv by entailer!. destruct ivp; try contradiction.
  forward_call (ish, Vptr b i, 0, iv).
  forward.
  forward_call (ish, Vptr b i, 4, iv).
  forward.
  forward_call (ish, Vptr b i, 8, iv).
  forward.
  forward_call (ish, Vptr b i, 12, iv).
  forward.
  entailer!. apply derives_refl'. f_equal. unfold chacha_init_st, chacha_consts. list_solve.
Qed.

Lemma body_chacha_load_key3 :
  @semax_body (QPvarspecs Chacha20poly1305.qp) (aead_imports3 Chacha20poly1305.CS ++ aead_G3) Chacha20poly1305.CS
    WgNoise.chacha20poly1305.code.f_chacha_load_key chacha_load_key_spec.
Proof.
  start_function.
  replace (data_at ish (tarray tuchar 32)) with (data_at ish (tarray tuchar (Zlength key))) by (rewrite H; reflexivity).
  assert_PROP (isptr ip) as Pip by entailer!. destruct ip; try contradiction.
  forward_call (ish, Vptr b i, 0, key).
  1: try (entailer!; simpl; rewrite Ptrofs.add_zero; reflexivity).
  forward.
  forward_call (ish, Vptr b i, 4, key).
  forward.
  forward_call (ish, Vptr b i, 8, key).
  forward.
  forward_call (ish, Vptr b i, 12, key).
  forward.
  forward_call (ish, Vptr b i, 16, key).
  forward.
  forward_call (ish, Vptr b i, 20, key).
  forward.
  forward_call (ish, Vptr b i, 24, key).
  forward.
  forward_call (ish, Vptr b i, 28, key).
  forward.
  entailer!.
  rewrite H. apply derives_refl.
Qed.

End AeadBodies.

Theorem aead_small_bodies3 :
  @semax_body (QPvarspecs Shim.qp) (aead_imports3 Shim.CS ++ aead_G3) Shim.CS
    WgNoise.shim.code.f___crypto_xor __crypto_xor_spec /\
  @semax_body (QPvarspecs Chacha.qp) (aead_imports3 Chacha.CS ++ aead_G3) Chacha.CS
    WgNoise.chacha.code.f_crypto_xor_cpy crypto_xor_cpy_spec /\
  @semax_body (QPvarspecs ChachaBlock.qp) (aead_imports3 ChachaBlock.CS ++ aead_G3) ChachaBlock.CS
    WgNoise.chacha_block.code.f_rol32 rol32_spec /\
  @semax_body (QPvarspecs ChachaBlock.qp) (aead_imports3 ChachaBlock.CS ++ aead_G3) ChachaBlock.CS
    WgNoise.chacha_block.code.f_put_unaligned_le32 put_unaligned_le32_spec /\
  @semax_body (QPvarspecs ChachaBlock.qp) (aead_imports3 ChachaBlock.CS ++ aead_G3) ChachaBlock.CS
    WgNoise.chacha_block.code.f_chacha_zeroize_state chacha_zeroize_state_spec /\
  @semax_body (QPvarspecs Chacha20poly1305.qp) (aead_imports3 Chacha20poly1305.CS ++ aead_G3) Chacha20poly1305.CS
    WgNoise.chacha20poly1305.code.f_put_unaligned_le64 put_unaligned_le64_spec /\
  @semax_body (QPvarspecs Chacha20poly1305.qp) (aead_imports3 Chacha20poly1305.CS ++ aead_G3) Chacha20poly1305.CS
    WgNoise.chacha20poly1305.code.f_chacha_init_consts chacha_init_consts_spec /\
  @semax_body (QPvarspecs Chacha20poly1305.qp) (aead_imports3 Chacha20poly1305.CS ++ aead_G3) Chacha20poly1305.CS
    WgNoise.chacha20poly1305.code.f_chacha_init chacha_init_spec /\
  @semax_body (QPvarspecs Chacha20poly1305.qp) (aead_imports3 Chacha20poly1305.CS ++ aead_G3) Chacha20poly1305.CS
    WgNoise.chacha20poly1305.code.f_chacha_load_key chacha_load_key_spec.
Proof.
  exact (conj body___crypto_xor3 (conj body_crypto_xor_cpy3 (conj body_rol32_3 (conj body_put_unaligned_le32_3
          (conj body_chacha_zeroize_state3 (conj body_put_unaligned_le64_3 (conj body_chacha_init_consts3
          (conj body_chacha_init3 body_chacha_load_key3)))))))).
Qed.
