-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Division.Stage
import GaussianModel.Foundations.PlanarCrossing.Division.EdgeIncidenceWire

open Finset Classical Module

namespace GaussianFoundations.Seed.Division

variable {L E W : Type} {ports : ℕ → List (Port (L ⊕ E))} {G : Finset ℕ} {ls : List L} {γ : ℕ}

lemma turns_op (op : ZMod 2 → ZMod 2 → ZMod 2) {φ ψ : Port W → ZMod 2} {v : List (Port W)} {a a' b b'}
    (h : Turns φ a v b) (h' : Turns ψ a' v b') : Turns (fun d => op (φ d) (ψ d)) (op a a') v (op b b') := by
  induction v generalizing a a' with
  | nil => exact congrArg₂ op h h'
  | cons d v ih => exact ⟨congrArg₂ op h.1 h'.1, ih h.2 h'.2⟩

lemma turns_zero (v : List (Port W)) : Turns 0 0 v 0 := by
  induction v with
  | nil => rfl
  | cons d v ih => exact ⟨rfl, ih⟩

lemma turns_sum {φ : Port W → ZMod 2} {v : List (Port W)} {a b} (h : Turns φ a v b) :
    (v.map fun d => φ d + φ (mate d)).sum = a + b := by
  induction v generalizing a with
  | nil => obtain rfl : a = b := h; exact (CharTwo.add_self_eq_zero a).symm
  | cons d v ih => rw [List.map_cons, List.sum_cons, ih h.2, h.1]; grind

lemma exists_small_spanning_set_boundary {σ M : Type} [Fintype σ] [AddCommGroup M] [Module (ZMod 2) M] (Φ : Set (σ → ZMod 2))
    (hΦ : ∀ op : ZMod 2 → ZMod 2 → ZMod 2, ∀ φ ∈ Φ, ∀ ψ ∈ Φ, (fun i => op (φ i) (ψ i)) ∈ Φ) (δ : (σ → ZMod 2) →+ M)
    (h3 : ∀ φ ∈ Φ, δ φ ≠ 0 → 3 ≤ #{i | φ i ≠ 0}) (U : Finset σ) :
    ∃ B : Finset M, 3 * #B ≤ #U ∧ ∀ φ ∈ Φ, (∀ i, φ i ≠ 0 → i ∈ U) → δ φ ∈ Submodule.span (ZMod 2) (B : Set M) := by
  induction U using Finset.strongInduction with | H U ih => ?_
  by_cases! split : ∃ χ ∈ Φ, ∃ i ∈ U, ∃ j ∈ U, χ i = 0 ∧ χ j ≠ 0
  · obtain ⟨χ, hχ, i, hi, j, hj, ei, ej⟩ := split
    obtain ⟨B, b1, b2⟩ := ih (U.filter (χ · = 0)) (filter_ssubset.2 ⟨j, hj, ej⟩)
    obtain ⟨C, c1, c2⟩ := ih (U.filter (¬ χ · = 0)) (filter_ssubset.2 ⟨i, hi, not_not.2 ei⟩)
    refine ⟨B ∪ C, by linarith [card_union_le B C, card_filter_add_card_filter_not (s := U) (χ · = 0)], fun φ hφ hU => ?_⟩
    have m1 := b2 _ (hΦ (fun a b => if b = 0 then a else 0) φ hφ χ hχ) (by grind)
    have m2 := c2 _ (hΦ (fun a b => if b = 0 then 0 else a) φ hφ χ hχ) (by grind)
    rw [coe_union, Submodule.span_union]
    convert Submodule.add_mem_sup m1 m2 using 1
    rw [← map_add]; congr 1; ext i; simp only [Pi.add_apply]; split_ifs <;> simp
  by_cases! ex : ∃ χ ∈ Φ, (∀ i, χ i ≠ 0 → i ∈ U) ∧ δ χ ≠ 0
  · obtain ⟨χ, hχ, hU, ne⟩ := ex
    refine ⟨{δ fun i => if i ∈ U then 1 else 0}, (h3 χ hχ ne).trans (card_le_card (by grind)), fun φ hφ hU => ?_⟩
    obtain rfl | ne := eq_or_ne φ 0
    · simp
    obtain ⟨j, hj⟩ := Function.ne_iff.1 ne
    refine Submodule.subset_span (mem_singleton.2 (congrArg δ (funext fun i => ?_)))
    split_ifs with hi
    · exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ fun e => hj (split φ hφ i hi j (hU j hj) e)
    · exact by_contra fun e => hi (hU i e)
  · exact ⟨∅, by simp, fun φ hφ hU => by simp [ex φ hφ hU]⟩

lemma another_port (h : OnSurface ports G ls γ) {φ : Port (L ⊕ E) → ZMod 2} (hφ : ∀ v ∈ G, ∃ a, Turns φ a (ports v) a)
    {c : ℕ → ℕ} {cl : Port (L ⊕ E) → ℕ} (hcl : ∀ v ∈ G, ∀ d ∈ ports v, cl d = c v) {d}
    (hd : d ∈ allPorts (G.val.map ports)) (h1 : φ d ≠ φ (mate d)) (h2 : cl (mate d) ≠ cl d) :
    ∃ d' ∈ allPorts (G.val.map ports), d' ≠ d ∧ cl d' = cl d ∧ φ d' ≠ φ (mate d') ∧
      ¬ (mate d' ∈ allPorts (G.val.map ports) ∧ cl (mate d') = cl d') := by
  by_contra! no
  have two : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  let S := (G.biUnion fun v => (ports v).toFinset).filter fun x => cl x = cl d ∧ φ x ≠ φ (mate x)
  have mem (x) : x ∈ S ↔ x ∈ allPorts (G.val.map ports) ∧ cl x = cl d ∧ φ x ≠ φ (mate x) := by simp [S, mem_ports]
  have s0 : ∑ x ∈ S, (φ x + φ (mate x)) = 0 := by
    rw [sum_filter, sum_biUnion fun u hu v hv ne => disjoint_left.2 fun x a b =>
      ne (h.owner hu hv (List.mem_toFinset.1 a) (List.mem_toFinset.1 b))]
    refine sum_eq_zero fun v hv => ?_
    by_cases e : c v = cl d
    · obtain ⟨a, ha⟩ := hφ v hv
      refine Eq.trans ?_ ((turns_sum ha).trans ((two a a).2 rfl))
      rw [← List.sum_toFinset _ (h.nodup_ports hv)]
      exact sum_congr rfl fun x hx => ite_eq_left_iff.2 fun n =>
        ((two _ _).2 (by_contra fun ne => n ⟨(hcl v hv x (List.mem_toFinset.1 hx)).trans e, ne⟩)).symm
    · exact sum_eq_zero fun x hx => by simp [hcl v hv x (List.mem_toFinset.1 hx), e]
  have s1 : ∑ x ∈ S.erase d, (φ x + φ (mate x)) = 0 := by
    refine sum_involution (fun x _ => mate x) (fun x _ => (two _ _).2 (by simp [add_comm])) (fun x _ _ => mate_ne x)
      (fun x hx => ?_) fun x _ => mate_mate x
    simp only [mem_erase, mem, mate_mate] at hx ⊢
    obtain ⟨a, b⟩ := no x hx.2.1 hx.1 hx.2.2.1 hx.2.2.2
    exact ⟨fun e => h2 (by rw [← e, mate_mate, b]), a, b.trans hx.2.2.1, hx.2.2.2.symm⟩
  rw [← add_sum_erase _ _ ((mem d).2 ⟨hd, rfl, h1⟩), s1, add_zero, two] at s0
  exact h1 s0

/-- Construction for euler used in `Seed.Division.ends_apply`, `Seed.Division.ends_single`. -/
noncomputable def ends (ports : ℕ → List (Port W)) (G : Finset ℕ) : (W → ZMod 2) →ₗ[ZMod 2] ℕ → ZMod 2 :=
  LinearMap.pi fun v => if v ∈ G then ∑ d ∈ (ports v).toFinset, LinearMap.proj d.1 else 0

lemma ends_apply (h : OnSurface ports G ls γ) (f : L ⊕ E → ZMod 2) {v : ℕ} (hv : v ∈ G) :
    ends ports G f v = ((ports v).map fun d => f d.1).sum := by
  simp only [ends, LinearMap.pi_apply, hv, ite_true, LinearMap.sum_apply, LinearMap.proj_apply]
  convert List.sum_toFinset _ (h.nodup_ports hv)

lemma ends_single (h : OnSurface ports G ls γ) {u v : ℕ} (hu : u ∈ G) (hv : v ∈ G) {d} (du : d ∈ ports u)
    (dv : mate d ∈ ports v) : ends ports G (Pi.single d.1 1) = Pi.single u 1 + Pi.single v 1 := by
  ext x
  by_cases hx : x ∈ G
  · have e (y : Port (L ⊕ E)) : (Pi.single d.1 1 : _ → ZMod 2) y.1 = (if y = d then 1 else 0) + if y = mate d then 1 else 0 := by
      obtain ⟨_, _ | _⟩ := y <;> obtain ⟨_, _ | _⟩ := d <;> simp [Pi.single_apply]
    have e1 : d ∈ ports x ↔ x = u := ⟨fun m => h.owner hx hu m du, fun e => e ▸ du⟩
    have e2 : mate d ∈ ports x ↔ x = v := ⟨fun m => h.owner hx hv m dv, fun e => e ▸ dv⟩
    rw [ends_apply h _ hx, ← List.sum_toFinset _ (h.nodup_ports hx), sum_congr rfl fun y _ => e y]
    simp [sum_add_distrib, e1, e2, Pi.single_apply]
  · simp [ends, hx, (ne_of_mem_of_not_mem hu hx).symm, (ne_of_mem_of_not_mem hv hx).symm]

theorem card_pairs_le {Γ : Cubic} (h : OnSurface ports Γ.G ls γ) (hw : IsEdgeNumberingWire ports Γ.G Γ.n) {c : ℕ → ℕ} (hc : Γ.Conn c)
    (T : Finset ℕ) (P : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P, p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 < p.2 ∧ 0 < Γ.link c p.1 p.2) :
    #P ≤ 3 * (#T + γ) := by
  obtain ⟨cl, hcl⟩ : ∃ cl : Port (L ⊕ E) → ℕ, ∀ v ∈ Γ.G, ∀ d ∈ ports v, cl d = c v := by
    choose! o o1 o2 using fun d => (mem_ports (G := Γ.G) (f := ports) (d := d)).1
    exact ⟨c ∘ o, fun v hv d hd => have m := mem_ports.2 ⟨v, hv, hd⟩; congrArg c (h.owner (o1 d m) hv (o2 d m) hd)⟩
  set A := allPorts (Γ.G.val.map ports)
  have same {x y : Port (L ⊕ E)} (e : x.1 = y.1) : x = y ∨ x = mate y := by
    obtain ⟨_, _ | _⟩ := x <;> obtain ⟨_, _ | _⟩ := y <;> simpa using e
  have self (f : ℕ → ZMod 2) : f + f = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  let In (x : Port (L ⊕ E)) := x ∈ A ∧ mate x ∈ A ∧ cl (mate x) = cl x
  let Z := (Submodule.pi {w | ∃ x, ¬ In x ∧ x.1 = w} fun _ => ⊥).map (ends ports Γ.G)
  have path (v) (hv : v ∈ Γ.G) : Pi.single v 1 + Pi.single (c v) 1 ∈ Z := by
    refine (hc.spread (fun u => Pi.single u 1 + Pi.single (c v) 1 ∈ Z) (fun u hu j hj e => ?_) v hv).2 (by simp [self])
    obtain e | ⟨w, b, du, dv⟩ := hw.cases hu j
    · rw [e]
    replace du := List.mem_of_getElem? du
    have hn := Γ.mem u hu j hj
    have m1 : _ ∈ A := mem_ports.2 ⟨_, hu, du⟩
    have m2 : _ ∈ A := mem_ports.2 ⟨_, hn, dv⟩
    have : Pi.single u 1 + Pi.single (Γ.n u j) 1 ∈ Z := by
      refine ⟨_, ?_, ends_single h hu hn du dv⟩
      rintro _ ⟨x, hx, rfl⟩
      refine Pi.single_eq_of_ne (fun e' => hx ?_) _
      obtain rfl | rfl := same e' <;> simp [In, m1, m2, hcl _ hu _ du, hcl _ hn _ dv, e]
    rw [← Z.add_mem_iff_right this, add_add_add_comm, self, zero_add]
  have (p : P) : ∃ d f, d ∈ A ∧ mate d ∈ A ∧ cl d = p.1.1 ∧ cl (mate d) = p.1.2 ∧
      ends ports Γ.G f = Pi.single p.1.1 1 + Pi.single p.1.2 1 ∧ ∀ x, ¬ In x → f x.1 = if x.1 = d.1 then 1 else 0 := by
    obtain ⟨-, -, lt, pos⟩ := hP p p.2
    obtain ⟨u, hu, j, hj, e1, e2⟩ := (Γ.link_pos c).1 pos
    obtain e | ⟨w, b, du, dv⟩ := hw.cases hu j
    · rw [e] at e2; omega
    replace du := List.mem_of_getElem? du
    have hn := Γ.mem u hu j hj
    obtain ⟨f, hf, e⟩ := Z.add_mem (path _ hu) (path _ hn)
    refine ⟨(.inr w, b), Pi.single (.inr w) 1 + f, mem_ports.2 ⟨_, hu, du⟩, mem_ports.2 ⟨_, hn, dv⟩,
      (hcl _ hu _ du).trans e1, (hcl _ hn _ dv).trans e2, ?_, fun x hx => ?_⟩
    · rw [map_add, e, ends_single h hu hn du dv, e1, e2]
      linear_combination self (Pi.single u 1) + self (Pi.single (Γ.n u j) 1)
    · simp [show f x.1 = 0 from hf _ ⟨x, hx, rfl⟩, Pi.single_apply]
  choose d f d1 d2 c1 c2 f1 f2 using this
  have lt (p : P) : p.1.1 < p.1.2 := (hP p p.2).2.2.1
  have ext {p q : P} (a : p.1.1 = q.1.1) (b : p.1.2 = q.1.2) : p = q := Subtype.ext (Prod.ext a b)
  let Face (φ : Port (L ⊕ E) → ZMod 2) := (∀ v ∈ Γ.G, ∃ a, Turns φ a (ports v) a) ∧
    ∀ x ∈ A, φ x ≠ φ (mate x) → In x ∨ ∃ p, x.1 = (d p).1
  let side (s : P × Bool) := bif s.2 then d s.1 else mate (d s.1)
  obtain ⟨B, b1, b2⟩ := exists_small_spanning_set_boundary ((· ∘ side) '' {φ | Face φ}) (by
      rintro op _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩
      refine ⟨fun x => op (φ x) (ψ x), ⟨fun v hv => ?_, fun x hx ne => ?_⟩, rfl⟩
      · exact ⟨_, turns_op op (hφ.1 v hv).choose_spec (hψ.1 v hv).choose_spec⟩
      · by_cases e : φ x = φ (mate x)
        exacts [hψ.2 x hx fun e' => ne (congrArg₂ op e e'), hφ.2 x hx e])
    (AddMonoidHom.mk' (fun φ (p : P) => φ (p, true) + φ (p, false)) fun _ _ => funext fun _ => add_add_add_comm ..) (by
      rintro _ ⟨φ, hφ, rfl⟩ ne
      obtain ⟨p, hp⟩ := Function.ne_iff.1 ne
      replace hp : φ (d p) ≠ φ (mate (d p)) := fun e => hp (CharTwo.add_eq_zero.2 e)
      have other (x) (hx : x = d p ∨ x = mate (d p)) :
          ∃ q, φ (d q) ≠ φ (mate (d q)) ∧ p ≠ q ∧ (cl x = q.1.1 ∨ cl x = q.1.2) := by
        have a1 := c1 p; have a2 := c2 p; have a3 := lt p
        obtain ⟨y, hy, y1, y2, y3, y4⟩ := another_port h hφ.1 hcl (d := x) (by obtain rfl | rfl := hx; exacts [d1 p, d2 p])
          (by obtain rfl | rfl := hx; exacts [hp, by simpa using hp.symm])
          (by obtain rfl | rfl := hx <;> (try rw [mate_mate]) <;> omega)
        obtain ⟨q, hq⟩ := (hφ.2 y hy y3).resolve_left fun i => y4 i.2
        replace hq := same hq
        refine ⟨q, by obtain rfl | rfl := hq; exacts [y3, by simpa using y3.symm], ?_, ?_⟩
        · rintro rfl; clear * - hx hq y1 y2 a1 a2 a3; grind
        · rw [← y2]; obtain rfl | rfl := hq; exacts [.inl (c1 q), .inr (c2 q)]
      obtain ⟨q, q1, q2, q3⟩ := other _ (.inl rfl)
      obtain ⟨r, r1, r2, r3⟩ := other _ (.inr rfl)
      have mem (q) (hq : φ (d q) ≠ φ (mate (d q))) : q ∈ image Prod.fst {i | (φ ∘ side) i ≠ 0} := by
        by_cases e : φ (d q) = 0
        · exact mem_image.2 ⟨(q, false), mem_filter.2 ⟨mem_univ _, fun e' => hq (e.trans e'.symm)⟩, rfl⟩
        · exact mem_image.2 ⟨(q, true), mem_filter.2 ⟨mem_univ _, e⟩, rfl⟩
      refine le_trans (two_lt_card.2 ⟨p, mem p hp, q, mem q q1, r, mem r r1, q2, r2, ?_⟩) card_image_le
      rintro rfl
      rw [c1] at q3; rw [c2] at r3
      have := lt p; have := lt q
      exact q2 (ext (by omega) (by omega))) univ
  obtain ⟨Λ, hΛ⟩ := h.handles
  let F := Fintype.linearCombination (ZMod 2) f
  let Ψ := (LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : T → ℕ) ∘ₗ ends ports Γ.G ∘ₗ F).prod (Λ ∘ₗ F)
  have hF (x y) (hy : ¬ In y) : F x y.1 = ∑ p, if y.1 = (d p).1 then x p else 0 := by
    simp [F, Fintype.linearCombination_apply, f2 _ y hy]
  have supp (x y) (hy : F x (y : Port (L ⊕ E)).1 ≠ 0) : In y ∨ ∃ p, y.1 = (d p).1 := by
    by_contra! no; exact hy (by simp [hF x y no.1, no.2])
  have key : LinearMap.ker Ψ ≤ Submodule.span (ZMod 2) B := fun x hx => by
    obtain ⟨k1, k2⟩ := Prod.ext_iff.1 (LinearMap.mem_ker.1 hx)
    obtain ⟨φ, φ1, φ2⟩ := hΛ (F x) ⟨Multiset.forall_mem_map_iff.2 fun v hv => by
        rw [← ends_apply h _ hv]
        by_cases hT : v ∈ T
        · exact congrFun k1 ⟨v, hT⟩
        simp only [F, Fintype.linearCombination_apply, map_sum, map_smul, f1, Finset.sum_apply]
        exact sum_eq_zero fun p _ => by
          simp [(ne_of_mem_of_not_mem (hP p p.2).1 hT).symm, (ne_of_mem_of_not_mem (hP p p.2).2.1 hT).symm],
      fun y hy => by_contra fun ne => hy (by
        obtain i | ⟨p, e⟩ := supp x y ne
        · exact i.1
        · obtain rfl | rfl := same e; exacts [d1 p, d2 p])⟩ k2
    convert b2 _ ⟨φ, ⟨fun v hv => φ2 _ (Multiset.mem_map_of_mem _ hv),
      fun y hy ne => supp x y fun e => ne (CharTwo.add_eq_zero.1 (φ1 y hy ▸ e))⟩, rfl⟩ fun _ _ => mem_univ _ using 1
    ext p
    refine Eq.trans (b := F x (d p).1) ?_ (φ1 _ (d1 p))
    rw [hF x _ fun i => (lt p).ne' (by rw [← c1, ← c2, i.2.2]), Fintype.sum_eq_single p, ite_eq_left rfl]
    refine fun q ne => ite_eq_right fun e => ?_
    have a1 := c1 p; have a2 := c2 p; have := lt p; have := lt q
    obtain e | e := same e <;> simp only [e, mate_mate, c1 q, c2 q] at a1 a2
    exacts [ne (ext a1 a2), by omega]
  have n1 : _ ≤ #B := (Submodule.finrank_mono key).trans (finrank_span_finset_le_card B)
  have n2 := Ψ.finrank_range_add_finrank_ker
  have n3 := (LinearMap.range Ψ).finrank_le
  simp only [finrank_prod, finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin, card_univ, Fintype.card_prod,
    Fintype.card_bool] at n2 n3 b1
  omega

theorem sparse {Γ : Cubic} (h : OnSurface ports Γ.G ls γ) (hw : IsEdgeNumberingWire ports Γ.G Γ.n) (c : ℕ → ℕ) (hc : Γ.Conn c) :
    Γ.Sparse c γ := fun T => by
  have := card_pairs_le h hw hc T {p ∈ T ×ˢ T | p.1 < p.2 ∧ 0 < Γ.link c p.1 p.2} (by grind)
  let F (A B : ℕ) := if A < B ∧ 0 < Γ.link c A B then 1 else 0
  rw [card_filter, sum_product' _ _ F] at this
  calc _ ≤ ∑ A ∈ T, ∑ B ∈ T, (F A B + F B A) :=
        sum_le_sum fun A _ => sum_le_sum fun B _ => by simp only [F, Γ.link_comm c B A]; split_ifs <;> omega
    _ ≤ _ := by simp only [sum_add_distrib]; rw [sum_comm (f := fun A B => F B A)]; omega

end GaussianFoundations.Seed.Division
