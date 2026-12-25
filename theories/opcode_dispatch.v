From Wasm Require Import datatypes_properties typing leb128 utf8.
From compcert Require Import Integers.
From parseque Require Import Parseque.
From Stdlib Require Import Strings.Byte ZArith.

From Wasm Require Import binary_format_parser.

(* Reference grammar from 58a3d3f: only language and its transitive
   dependents are repeated here; all other definitions are shared. *)
Module Original.
Section Language.
Context
  {Toks : nat -> Type} `{Sized Toks byte}
  {M : Type -> Type} `{RawMonad M} `{RawAlternative M}.

Local Notation byte_parser := (@byte_parser Toks M).
Local Notation Language := (@Language Toks M).
Local Arguments MkLanguage {_ _ _}.
Definition language : [ Language ] := Fix Language (fun k rec =>
  let be_aux := Induction.map _be _ rec in
  let bes_end_with_x0b_aux := Induction.map _bes_end_with_x0b _ rec in
  let bes_end_with_x05_aux := Induction.map _bes_end_with_x05 _ rec in
  let bes_end_with_x0b_or_x05_ctd_aux := Induction.map _bes_end_with_x0b_or_x05_ctd _ rec in
  let parse_block :=
    exact_byte x02 &> ((BI_block <$> parse_block_type) <*> bes_end_with_x0b_aux) in
  let parse_loop :=
    exact_byte x03 &> ((BI_loop <$> parse_block_type) <*> bes_end_with_x0b_aux) in
  let parse_if_body :=
    (((fun x y => (x, y)) <$> parse_block_type) <*> bes_end_with_x0b_or_x05_ctd_aux) in
  let parse_if :=
    (fun '(x, (y, z)) => BI_if x y z) <$> (exact_byte x04 &> parse_if_body) in
  let parse_be :=
    parse_unreachable <|>
    parse_nop <|>
    parse_block <|>
    parse_loop <|>
    parse_if <|>
    parse_br <|>
    parse_br_if <|>
    parse_br_table <|>
    parse_return <|>
    parse_call <|>
    parse_call_indirect <|>
    parse_return_call <|>
    parse_return_call_indirect <|>
    parse_reference_instruction <|>
    parse_parametric_instruction <|>
    parse_variable_instruction <|>
    parse_table_instruction <|>
    parse_memory_instruction <|>
    parse_numeric_instruction in
  let parse_bes_end_with_x0b :=
    (exact_byte x0b $> nil) <|>
    ((cons <$> parse_be) <*> bes_end_with_x0b_aux) in
  let parse_bes_end_with_x05 :=
    (exact_byte x05 $> nil) <|>
    ((cons <$> parse_be) <*> bes_end_with_x05_aux) in
  let parse_bes_end_with_x0b_or_x05_ctd :=
    ((nil, nil) <$ exact_byte x0b) <|>
    (((fun x => (nil, x)) <$ exact_byte x05) <*> parse_bes_end_with_x0b) <|>
    (((fun x '(y, z) => (cons x y, z)) <$> parse_be) <*> bes_end_with_x0b_or_x05_ctd_aux) in
  MkLanguage parse_be parse_bes_end_with_x0b parse_bes_end_with_x05 parse_bes_end_with_x0b_or_x05_ctd).

Definition parse_be : [ byte_parser basic_instruction ] := fun n => _be n (language n).

Definition parse_bes_end_with_x0b : [ byte_parser (list basic_instruction) ] := fun n => _bes_end_with_x0b n (language n).

Definition parse_expr {n} : byte_parser (list basic_instruction) n :=
  parse_bes_end_with_x0b n.

Definition parse_module_global {n} : byte_parser module_global n :=
  ((fun ty e => {| modglob_type := ty; modglob_init := e |}) <$> parse_global_type) <*> parse_expr.

Definition parse_module_element_0 {n} : byte_parser module_element n :=
  ((fun es (fids: list funcidx) =>
      {| modelem_type := T_funcref;
        modelem_init := List.map (fun y => cons (BI_ref_func y) nil) fids;
        modelem_mode := ME_active 0%N es; |})
     <$> parse_expr) <*> parse_vec parse_funcidx.

Definition parse_module_element_2 {n} : byte_parser module_element n :=
  ((((fun (x: tableidx) es t (fids: list funcidx) =>
        {| modelem_type := t;
          modelem_init := List.map (fun y => cons (BI_ref_func y) nil) fids;
          modelem_mode := ME_active x es; |})
       <$> parse_tableidx) <*> parse_expr) <*> parse_elemkind) <*> parse_vec parse_funcidx.

Definition parse_module_element_4 {n} : byte_parser module_element n :=
  ((fun es els =>
      {| modelem_type := T_funcref;
        modelem_init := els;
        modelem_mode := ME_active 0%N es; |})
     <$> parse_expr) <*> parse_vec parse_expr.

Definition parse_module_element_5 {n} : byte_parser module_element n :=
  ((fun t els =>
      {| modelem_type := t;
        modelem_init := els;
        modelem_mode := ME_passive; |})
     <$> parse_reference_type) <*> parse_vec parse_expr.

Definition parse_module_element_6 {n} : byte_parser module_element n :=
  ((((fun (x: tableidx) es t els =>
        {| modelem_type := t;
          modelem_init := els;
          modelem_mode := ME_active x es; |})
       <$> parse_tableidx) <*> parse_expr) <*> parse_reference_type) <*> parse_vec parse_expr.

Definition parse_module_element_7 {n} : byte_parser module_element n :=
  ((fun t els =>
      {| modelem_type := t;
        modelem_init := els;
        modelem_mode := ME_declarative; |})
     <$> parse_reference_type) <*> parse_vec parse_expr.

Definition parse_module_element {n}: byte_parser module_element n :=
  assert_u32 0%N &> parse_module_element_0 <|>
  assert_u32 1%N &> parse_module_element_1 <|>
  assert_u32 2%N &> parse_module_element_2 <|>
  assert_u32 3%N &> parse_module_element_3 <|>
  assert_u32 4%N &> parse_module_element_4 <|>
  assert_u32 5%N &> parse_module_element_5 <|>
  assert_u32 6%N &> parse_module_element_6 <|>
  assert_u32 7%N &> parse_module_element_7.

Definition parse_code_func {n} : byte_parser module_func_without_type n :=
  guardM
    (fun '(locals, e) =>
       match verify_locals locals with
       | Some ts => Some (ts, e)
       | None => None
     end)
    (parse_vec parse_locals <&> parse_expr).

Definition parse_code {n} : byte_parser module_func_without_type n :=
  parse_u32_as_N >>= (fun sz => assert_sized parse_code_func (fun szn => N.eqb sz szn)).

Definition parse_module_data_0 {n} : byte_parser module_data n :=
  ((fun es (init: list byte) =>
      {| moddata_init := List.map compcert_byte_of_byte init; moddata_mode := MD_active 0%N es; |})
     <$> parse_expr) <*> parse_vec anyTok.

Definition parse_module_data_2 {n} : byte_parser module_data n :=
  (((fun x es (init: list byte) =>
       {| moddata_init := List.map compcert_byte_of_byte init; moddata_mode := MD_active x es; |})
      <$> parse_memidx) <*> parse_expr) <*> parse_vec anyTok.

Definition parse_module_data {n} : byte_parser module_data n :=
  assert_u32 0%N &> parse_module_data_0 <|>
  assert_u32 1%N &> parse_module_data_1 <|>
  assert_u32 2%N &> parse_module_data_2.

Definition parse_globalsec {n} : byte_parser (list module_global) n :=
  exact_byte x06 &> parse_u32_as_N &> parse_vec parse_module_global.

Definition parse_elemsec {n} : byte_parser (list module_element) n :=
  exact_byte x09 &> parse_u32_as_N &> parse_vec parse_module_element.

Definition parse_codesec {n} : byte_parser (list module_func_without_type) n :=
  exact_byte x0a &> parse_u32_as_N &> parse_vec parse_code.

Definition parse_datasec {n} : byte_parser (list module_data) n :=
  exact_byte x0b &> parse_u32_as_N &> parse_vec parse_module_data.

Definition parse_globalsec_wrapper {n} : byte_parser (list module_global) n :=
  (parse_with_customsec_star_before parse_globalsec).

Definition parse_elemsec_wrapper {n} : byte_parser (list module_element) n :=
  (parse_with_customsec_star_before parse_elemsec).

Definition parse_codesec_wrapper {n} : byte_parser (list module_func_without_type) n :=
  (parse_with_customsec_star_before parse_codesec).

Definition parse_datasec_wrapper {n} : byte_parser (list module_data) n :=
  (parse_with_customsec_star_before parse_datasec).

Definition parse_module_sections_after {n} {A} (f: byte_parser A n) : byte_parser module n :=
  guardM
  (fun results =>
     match results with
     | (_, otypes, oimports, ofts, otables, omems, oglobals, oexports, ostart, oelems, odatacount, ocodes, odatas) =>
         let types := option_to_list otypes in
         let imports := option_to_list oimports in
         let fts := option_to_list ofts in
         let tables := option_to_list otables in
         let mems := option_to_list omems in
         let globals := option_to_list oglobals in
         let exports := option_to_list oexports in
         let elems := option_to_list oelems in
         let codes := option_to_list ocodes in
         let datas := option_to_list odatas in
   (* Check that the information across different sections are consistent *)
         if (Nat.eqb (List.length fts) (List.length codes)) then
           if (datacount_agree (N.of_nat (List.length datas)) odatacount) then
             if (datacount_presence_agree codes odatacount) then
             Some {|
               mod_types := types;
               mod_funcs :=
                 List.map
                   (fun '(a, (b, c)) =>
                      {| modfunc_type := a; modfunc_locals := b; modfunc_body := c |})
                   (List.combine fts codes);
               mod_tables := tables;
               mod_mems := mems;
               mod_globals := globals;
               mod_elems := elems;
               mod_datas := datas;
               mod_start := ostart;
               mod_imports := imports;
               mod_exports := exports
               |}
             else None
           else None
         else None
     end
  )
  (parse_with_customsec_star_after
  (* "<&?>" is right associative, but we want the other way round here *)
  (((((((((((((f <&?>
  parse_typesec_wrapper) <&?>
  parse_importsec_wrapper) <&?>
  parse_funcsec_wrapper) <&?>
  parse_tablesec_wrapper) <&?>
  parse_memsec_wrapper) <&?>
  parse_globalsec_wrapper) <&?>
  parse_exportsec_wrapper) <&?>
  parse_startsec_wrapper) <&?>
  parse_elemsec_wrapper) <&?>
  parse_datacountsec_wrapper) <&?>
  parse_codesec_wrapper) <&?>
  parse_datasec_wrapper))).

Definition parse_module {n} : byte_parser module n :=
  parse_module_sections_after
    (parse_magic &>
     parse_version).

End Language.

Definition run_parse_module (bs: list byte) : option module :=
  run bs (fun n => parse_module).

End Original.

(* The executable runner uses option. Compare actual results, including the
   remainder and its size proof, without equating functions or assuming laws
   for arbitrary effects. *)
Module Equivalence.
Local Notation P := (Parser (SizedList byte) byte option).
Local Notation L := (@Language (SizedList byte) option).
Definition same {A n} (p q : P A n) :=
  forall m (h : m <= n) (ts : SizedList byte m), runParser p h ts = runParser q h ts.

(* Recover the algebras from the definitions rather than restating them. *)
Ltac get_step lang :=
  let t := eval cbv beta delta [language Original.language] in lang in
  lazymatch t with Fix _ ?alg => exact alg end.
Definition fast : forall k, Box L k -> L k := ltac:(get_step (language (Toks:=SizedList byte) (M:=option))).
Definition slow : forall k, Box L k -> L k := ltac:(get_step (Original.language (Toks:=SizedList byte) (M:=option))).

Lemma last_fail {A} (r : option A) : r = Category.alt r (fun _ => None).
Proof. destruct r; reflexivity. Qed.

Lemma dispatch k (rec : Box L k) : same (_be k (fast k rec)) (_be k (slow k rec)).
Proof.
  intros m h [xs e]. subst m. destruct xs as [|b xs].
  - reflexivity.
  - destruct b.
    (* Goal indices are opcode + 1. In the single-family cases the
       original alternatives after the selected parser all reduce to
       failure, even when its immediate is malformed. The numeric fallback
       and the shared fc/fd suffixes are already convertible. *)
    1-5,13-20,27-29,33-39,41-65,209-211: match goal with |- ?x = _ => exact (last_fail x) end.
    all: match goal with |- ?x = _ => exact (eq_refl x) end.
Qed.

(* Combinator congruence, including recursive vector and section parsing. *)
Definition boxed {A n} (p q : Box (P A) n) :=
  forall m (h : m < n), same (call p h) (call q h).
Section Rules.
Context {A B : Type} {n : nat} {p q : P A n}.
Lemma same_refl : same p p.
Proof. red; reflexivity. Qed.

Lemma same_map (f : A -> B) : same p q -> same (f <$> p) (f <$> q).
Proof. intros E m h ts. unfold Combinators.map. cbn [runParser]. now rewrite E. Qed.

Lemma same_guard (f : A -> option B) : same p q -> same (guardM f p) (guardM f q).
Proof. intros E m h ts. unfold guardM. cbn [runParser]. now rewrite E. Qed.

Lemma same_alt {r s : P A n} : same p q -> same r s -> same (p <|> r) (q <|> s).
Proof.
  intros E F m h ts. unfold Combinators.alt, delay_parser. cbn [runParser].
  now rewrite E, F.
Qed.

Lemma same_box : same p q -> boxed (box p) (box q).
Proof. intros E m h i l ts. apply E. Qed.

Lemma same_ab {f g : A -> Box (P B) n} :
  same p q -> (forall a, boxed (f a) (g a)) -> same (p &>>= f) (q &>>= g).
Proof.
  intros E F m h ts. unfold andbind. cbn [runParser]. rewrite E.
  destruct (runParser q h ts) as [v|]; [|reflexivity].
  cbn [Category.bind _bind optionRawMonad option_rect]. now rewrite F.
Qed.

Lemma same_am {r s : Box (P B) n} :
  same p q -> boxed r s -> same (p <&?> r) (q <&?> s).
Proof.
  intros E F m h ts. unfold andm, andmbind. cbn [runParser]. rewrite E.
  destruct (runParser q h ts) as [v|]; [|reflexivity].
  cbn [Category.bind _bind optionRawMonad option_rect]. now rewrite F.
Qed.
End Rules.
Lemma same_and {A B n} {p q : P A n} {r s : Box (P B) n} :
  same p q -> boxed r s -> same (p <&> r) (q <&> s).
Proof. intros E F. apply same_ab; auto. Qed.

Lemma same_rand {A B n} {p q : P A n} {r s : Box (P B) n} :
  same p q -> boxed r s -> same (p &> r) (q &> s).
Proof. intros E F. apply same_map, same_and; auto. Qed.

Lemma same_app {A B n} {f g : P (A -> B) n} {r s : Box (P A) n} :
  same f g -> boxed r s -> same (f <*> r) (g <*> s).
Proof. intros E F. apply same_map, same_ab; auto. intros a m h. apply same_map, F. Qed.

Lemma same_trans {A n} (p q r : P A n) : same p q -> same q r -> same p r.
Proof. intros E F m h ts. now rewrite E, F. Qed.

Lemma same_bind {A B n} {p q : P A n} {f g : A -> Box (P B) n} :
  same p q -> (forall a, boxed (f a) (g a)) -> same (p >>= f) (q >>= g).
Proof. intros E F. apply same_map, same_ab; auto. Qed.

Lemma same_size {A n} {p q : P A n} (f : N -> bool) :
  same p q -> same (assert_sized p f) (assert_sized q f).
Proof.
  intro E. apply same_guard. intros m h ts.
  unfold sized_parser. cbn [runParser]. now rewrite E.
Qed.

Lemma same_vec {A n} {p q : P A n} : same p q -> same (parse_vec p) (parse_vec q).
Proof.
  intro E. apply same_alt; [apply same_refl|].
  apply same_bind; [apply same_refl|]. intro k. apply same_box.
  destruct k as [|k]; [apply same_refl|]. cbn [parse_vec_aux].
  induction k; cbn [parse_vec_aux_positive];
    repeat first [assumption | apply same_map | apply same_ab | intro; apply same_box].
Qed.

(* Lift a relation through Parseque's bounded recursion, by induction
   on the fuel of FixBox (not the size of the returned value). *)
Lemma same_fix {A : nat -> Type} (R : forall n, A n -> A n -> Prop)
  (f g : forall n, Box A n -> A n)
  (step : forall n x y, (forall m (h : m < n), R m (call x h) (call y h)) ->
                      R n (f n x) (g n y)) :
  forall n, R n (Fix A f n) (Fix A g n).
Proof.
  assert (aux : forall k m (h : m < k),
    R m (call (FixBox f k) h) (call (FixBox g k) h)).
  { induction k; intros m h.
    - elim (Nat.nlt_0_r m h).
    - cbn [FixBox call]. apply step. intros i l. apply IHk. }
  intro n. apply aux.
Qed.

Lemma same_before {A n} {p q : P A n} : same p q ->
  same (parse_with_customsec_star_before p) (parse_with_customsec_star_before q).
Proof.
  pose (R := fun k (x y : P (A -> A) k -> P A k -> P A k) =>
    forall op v w, same v w -> same (x op v) (y op w)).
  pose (step := fun k (rec : Box (fun i => P (A -> A) i -> P A i -> P A i) k)
    op val => Combinators.alt (iterater_aux k rec op val) val).
  assert (aux : forall k, R k (Fix _ step k) (Fix _ step k)).
  { apply same_fix. intros k x y IH op v w E. unfold step.
    (* iterater uses undelayed alt. *)
    assert (F : same (iterater_aux k x op v) (iterater_aux k y op w)).
    { intros m h ts. unfold iterater_aux. cbn [runParser].
      destruct (runParser op h ts) as [s|]; [|reflexivity].
      cbn [Category.bind _bind optionRawMonad option_rect].
      unfold R in IH. erewrite IH; [reflexivity|].
      intros i l u. apply E. }
    intros m h ts. unfold Combinators.alt. cbn [runParser]. now rewrite F, E. }
  apply aux.
Qed.

Lemma same_after {A n} {p q : P A n} : same p q ->
  same (parse_with_customsec_star_after p) (parse_with_customsec_star_after q).
Proof.
  intros E m h ts. unfold parse_with_customsec_star_after, iteratel.
  cbn [runParser]. now rewrite E.
Qed.

Definition related n (x y : L n) :=
  same (_be n x) (_be n y) /\
  same (_bes_end_with_x0b n x) (_bes_end_with_x0b n y) /\
  same (_bes_end_with_x05 n x) (_bes_end_with_x05 n y) /\
  same (_bes_end_with_x0b_or_x05_ctd n x) (_bes_end_with_x0b_or_x05_ctd n y).

Ltac congruence_step :=
  lazymatch goal with
  | |- same ?p ?p => apply same_refl
  | |- boxed ?p ?p => intros ? ?; apply same_refl
  | |- boxed (box _) _ => apply same_box
  | |- same (_ <|> _) _ => apply same_alt
  | |- same (_ <$> _) _ => apply same_map
  | |- same (_ <*> _) _ => apply same_app
  | |- same (_ &> _) _ => apply same_rand
  | |- same (_ <&> _) _ => apply same_and
  | |- same (_ <&?> _) _ => apply same_am
  | |- same (_ >>= _) _ => apply same_bind; [apply same_refl|intro]
  | |- same (guardM _ _) _ => apply same_guard
  | |- same (assert_sized _ _) _ => apply same_size
  | |- same (parse_vec _) _ => apply same_vec
  | |- same (parse_with_customsec_star_before _) _ => apply same_before
  | |- same (parse_with_customsec_star_after _) _ => apply same_after
  end.

Lemma language_related n : related n (Fix L fast n) (Fix L slow n).
Proof.
  revert n. apply same_fix. intros k x y IH.
  assert (B : boxed (Induction.map _bes_end_with_x0b k x)
                    (Induction.map _bes_end_with_x0b k y)).
  { intros i h. exact (proj1 (proj2 (IH i h))). }
  assert (D : boxed (Induction.map _bes_end_with_x05 k x)
                    (Induction.map _bes_end_with_x05 k y)).
  { intros i h. exact (proj1 (proj2 (proj2 (IH i h)))). }
  assert (C : boxed (Induction.map _bes_end_with_x0b_or_x05_ctd k x)
                    (Induction.map _bes_end_with_x0b_or_x05_ctd k y)).
  { intros i h. exact (proj2 (proj2 (proj2 (IH i h)))). }
  assert (E : same (_be k (fast k x)) (_be k (slow k y))).
  { apply (same_trans _ (_be k (slow k x))); [apply dispatch|].
    cbv beta iota zeta delta [slow _be].
    repeat first [congruence_step | assumption]. }
  split; [exact E|].
  cbv beta iota zeta delta [fast slow _be] in E.
  cbv beta iota zeta delta [fast slow _bes_end_with_x0b _bes_end_with_x05
    _bes_end_with_x0b_or_x05_ctd].
  repeat split; repeat first [congruence_step | assumption].
Qed.

Lemma same_expr {n} : same (parse_expr : P _ n) Original.parse_expr.
Proof. exact (proj1 (proj2 (language_related n))). Qed.

Lemma same_module {n} : same (parse_module : P _ n) Original.parse_module.
Proof.
  unfold parse_module, Original.parse_module.
  (* Unfold corresponding grammar productions one layer at a time. *)
  repeat first [congruence_step | lazymatch goal with
    | |- same parse_expr _ => apply same_expr
    | |- same ?p ?q =>
      let x := eval red in p in let y := eval red in q in change (same x y)
    end].
Qed.
End Equivalence.

Definition run_parse_module_optimized := run_parse_module.
Definition run_parse_module_original := Original.run_parse_module.
Theorem opcode_dispatch_correct : forall bytes,
  run_parse_module_optimized bytes = run_parse_module_original bytes.
Proof.
  intro bytes. unfold run_parse_module_optimized, run_parse_module_original,
    run_parse_module, Original.run_parse_module, run.
  now rewrite Equivalence.same_module.
Qed.
