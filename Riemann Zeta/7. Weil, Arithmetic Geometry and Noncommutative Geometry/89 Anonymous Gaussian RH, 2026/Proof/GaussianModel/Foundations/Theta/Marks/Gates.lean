-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.Marks.FlagLevel
import GaussianModel.Foundations.ChargedBits.Defs
import GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations.Theta.Marks
open GaussianFoundations.Flag Equiv Function Finset
open scoped Classical
variable {L : Lin} [World L] {C : ℝ}

section
variable {β : Type} [Fintype β] {site : β → Site} (𝒞 : Charges L site C) (γ δ : Perm (β → Bool)) (y z : Flag (L.Sub Unit)) (ξ η : β → ℝ)

/-- Construction for gates used in `Theta.Marks.isEmb`, `Theta.Marks.move`. -/
def gateSubspaceMap : Map (L.Sub Unit) (L.Sub Unit) := .ofRk (𝒞.gate γ ·) (fun _ _ => (𝒞.gate γ).mono) (by simp) (by simp)

theorem isEmb : (gateSubspaceMap 𝒞 γ).IsEmb := ⟨⟨(𝒞.gate γ).rk_eq⟩, (𝒞.gate γ).map_inf⟩

/-- `y.map (gateSubspaceMap 𝒞 γ)`, as used in `Theta.Marks.move_mul`, `Theta.Marks.move_add`. -/
def move : Flag (L.Sub Unit) := y.map (gateSubspaceMap 𝒞 γ)

@[simp] theorem move_apply (t) : move 𝒞 γ y t = 𝒞.gate γ (y t) := rfl
theorem move_mul : move 𝒞 (γ * δ) y = move 𝒞 γ (move 𝒞 δ y) := Flag.ext fun _ => 𝒞.gate_mul ..
theorem move_add : move 𝒞 γ (y + z) = move 𝒞 γ y + move 𝒞 γ z := (isEmb 𝒞 γ).map_add y z
@[simp] theorem dist_move : dist (move 𝒞 γ y) (move 𝒞 γ z) = dist y z := (isEmb 𝒞 γ).dist y z
@[simp] theorem norm_move : ‖move 𝒞 γ y‖ = ‖y‖ := (isEmb 𝒞 γ).norm y
@[simp] theorem mean_move : (move 𝒞 γ y).mean = y.mean := (isEmb 𝒞 γ).mean y
@[simp] theorem meanOn_move (V) : (move 𝒞 γ y).meanOn (𝒞.gate γ V) = y.meanOn V := (isEmb 𝒞 γ).meanOn y V

theorem dist_move_mul : dist (move 𝒞 (γ * δ) y) y ≤ dist (move 𝒞 δ y) y + dist (move 𝒞 γ y) y :=
  (dist_triangle _ (move 𝒞 γ y) _).trans (by simp [move_mul])

theorem q_add : 𝒞.q (ξ + η) = 𝒞.q ξ + 𝒞.q η := additive_of_pair (by simp [𝒞.pair_q, mul_add, sum_add_distrib]) ξ η
theorem norm_q : ‖𝒞.q ξ‖ ^ 2 = ∑ b, ξ b ^ 2 := by rw [← pair_self, 𝒞.pair_q]; simp [sq]

end

variable {R P G : Type} (e : (R → Bool) ≃ G) (π π' : (P → Bool) → Perm G) (σ : Perm (P → Bool)) {J : Set P}

/-- Construction for gates used in `Theta.Marks.act_apply`, `Theta.Marks.act_mul_side`. -/
def act : ((P → Bool) → Perm G) →* Perm (R ⊕ P → Bool) := .mk' (fun π =>
  { toFun x := Sum.elim (e.symm (π (x ∘ .inr) (e (x ∘ .inl)))) (x ∘ .inr)
    invFun x := Sum.elim (e.symm ((π (x ∘ .inr)).symm (e (x ∘ .inl)))) (x ∘ .inr)
    left_inv x := by simp
    right_inv x := by simp }) fun _ _ => Equiv.ext fun x => by simp

theorem act_apply (x) : act e π x = Sum.elim (e.symm (π (x ∘ .inr) (e (x ∘ .inl)))) (x ∘ .inr) := rfl

/-- Construction for gates used in `Theta.Marks.act_mul_side`, `Theta.Marks.gate_side_q_eq_self`. -/
def side : Perm (R ⊕ P → Bool) :=
  ⟨fun x => Sum.elim (x ∘ .inl) (σ (x ∘ .inr)), fun x => Sum.elim (x ∘ .inl) (σ.symm (x ∘ .inr)), fun x => by simp, fun x => by simp⟩

theorem act_mul_side : act e π * side σ = side σ * act e fun p => π (σ p) := Equiv.ext fun x => by simp [act_apply, side]

variable {π} in
theorem isGate_act_of_dependsOn (h : DependsOn π J) : IsGate (Sum.inr '' Jᶜ)ᶜ (act e π) := by
  refine ⟨by simp [act_apply], fun x y k => ?_⟩
  rw [act_apply, act_apply, show x ∘ .inl = y ∘ .inl from funext fun _ => k _ (by simp), @h (x ∘ .inr) (y ∘ .inr) fun _ _ => k _ (by simpa)]
  rintro (_ | _) m
  exacts [rfl, k _ m]

/-- Construction for gates used in `Theta.Marks.exists_sign`, `Theta.Marks.gate_side_q_eq_self`. -/
abbrev vec (a : ℝ) (η : P → ℝ) : R ⊕ P → ℝ := Sum.elim (fun _ => a) η

variable [Fintype R] [Fintype P]

section
variable {site : R ⊕ P → Site} (𝒞 : Charges L site C) (a t : ℝ) {η : P → ℝ}

theorem gate_side_q_eq_self : 𝒞.gate (side σ) (𝒞.q (vec a 0) t) = 𝒞.q (vec a 0) t :=
  𝒞.gate_q (I := Set.range .inr) t ⟨by simp [side], by simp +contextual [side, comp_def]⟩ (by simp)

variable {π a} in
theorem gate_act_eq_self_of_dependsOn (h : DependsOn π J) (k : ∀ p ∈ J, η p = a) : 𝒞.gate (act e π) (𝒞.q (vec a η) t) = 𝒞.q (vec a η) t :=
  𝒞.gate_q t (isGate_act_of_dependsOn e h) (by rintro (_ | _) m (_ | _) n <;> simp_all [-Set.mem_image, Sum.inr_injective.mem_set_image])

/-- `dist (𝒞.gate (act e π) (𝒞.q (vec a 0) t)) (𝒞.q (vec a 0) t)`, as used in `Theta.Marks.cost_subadditive_mul`, `Theta.Marks.cost_functional_comp_eq`. -/
def cost : ℝ := dist (𝒞.gate (act e π) (𝒞.q (vec a 0) t)) (𝒞.q (vec a 0) t)

theorem cost_subadditive_mul : cost e (π * π') 𝒞 a t ≤ cost e π' 𝒞 a t + cost e π 𝒞 a t :=
  (dist_triangle _ (𝒞.gate (act e π) (𝒞.q (vec a 0) t)) _).trans (by simp [cost, 𝒞.gate_mul])

theorem gate_side_gate_act_comp : 𝒞.gate (side σ) (𝒞.gate (act e fun p => π (σ p)) (𝒞.q (vec a 0) t)) = 𝒞.gate (act e π) (𝒞.q (vec a 0) t) := by
  rw [← 𝒞.gate_mul, ← act_mul_side, 𝒞.gate_mul, gate_side_q_eq_self]

theorem cost_functional_comp_eq : cost e (fun p => π (σ p)) 𝒞 a t = cost e π 𝒞 a t := by
  rw [cost, ← (𝒞.gate (side σ)).dist_eq, gate_side_gate_act_comp, gate_side_q_eq_self, cost]

variable [AddCommGroup G]

theorem cost_carry_le_card_mul_eight_mul_dist (p : P) {f : (P → Bool) → G} (h : ∀ x b, f (update x p b) = f x) (A : Finset G) :
    cost e (fun x => .addLeft (if f x ∈ A then f x else 0)) 𝒞 a t ≤ #A * (8 * dist (𝒞.q (vec a 0) t) (𝒞.q (vec a (Pi.single p a)) t)) := by
  set d := dist (𝒞.q (vec a 0) t) (𝒞.q (vec a (Pi.single p a)) t)
  have bit (ι : Perm G) : cost e (fun x => if x p then ι else 1) 𝒞 a t ≤ d + d := by
    refine (dist_triangle_right ..).trans (add_le_add (le_of_eq ?_) le_rfl)
    rw [← gate_act_eq_self_of_dependsOn e 𝒞 t (π := fun x => if x p then ι else 1) (η := Pi.single p a) (J := {p}) (by simp +contextual [DependsOn]) (by simp), Emb.dist_eq]
  have inv (b g : G) : cost e (fun x => if f x = g then .subLeft b else 1) 𝒞 a t ≤ (d + d) + (d + d) := by
    have i : Involutive fun x => update x p (x p ^^ f x = g) := fun x => by simp [h]
    convert (cost_subadditive_mul ..).trans (add_le_add (bit (.subLeft b)) ((cost_functional_comp_eq e _ i.toPerm ..).trans_le (bit (.subLeft b)))) using 2
    ext x; by_cases f x = g <;> cases k : x p <;> simp_all
  induction A using Finset.induction with
  | empty => simp [cost, ← Pi.one_def, 𝒞.gate_one]
  | insert g A n ih =>
    convert (cost_subadditive_mul ..).trans (add_le_add ih ((cost_subadditive_mul ..).trans (add_le_add (inv 0 g) (inv g g)))) using 1
    · congr; ext x; by_cases k : f x = g <;> simp [k, n]
    · rw [card_insert_of_notMem n]; push_cast; ring

end

theorem exists_sign [AddCommGroup G] {site : R ⊕ R ⊕ P → Site} (𝒞 : Charges L site C) {a B : ℝ} (n : Fintype.card R * a ^ 2 = 1)
    (p : 0 < B) (l : C ≤ B ^ 2 / 16) : ∃ b, b ^ 2 = a ^ 2 ∧
      B⁻¹ / 3 ≤ dist (move 𝒞 (act e fun x => .addLeft (-e (x ∘ .inl))) (𝒞.q (vec b 0))) (𝒞.q (vec b 0)) := by
  let J := act e fun x : R ⊕ P → Bool => .subLeft (-e (x ∘ .inl))
  have i : Involutive (Sum.elim (.inr ∘ .inl) (Sum.map id .inr) : R ⊕ R ⊕ P → R ⊕ R ⊕ P) := by rintro (_ | _ | _) <;> rfl
  obtain ⟨S, hS⟩ : ∃ S : Perm (R ⊕ R ⊕ P → Bool), ∀ x, S x = x ∘ i.toPerm := ⟨i.toPerm.arrowCongr (.refl _), fun _ => rfl⟩
  have neg b : move 𝒞 (act e fun x => .addLeft (-e (x ∘ .inl))) (𝒞.q (vec b 0)) = move 𝒞 J (𝒞.q (vec b 0)) := Flag.ext fun t => by
    rw [move_apply, move_apply, show J = act e (fun x => .addLeft (-e (x ∘ .inl))) * act e fun _ => .neg G by
      rw [← map_mul]; refine congrArg (act e) ?_; ext; simp [sub_eq_add_neg], 𝒞.gate_mul, gate_act_eq_self_of_dependsOn e 𝒞 t (dependsOn_const _) (by simp)]
  have three : J * (S * J * S * J) = S := by ext x (b | b | b) <;> simp [J, hS, act_apply, comp_def, sub_eq_add_neg]
  let r := 𝒞.q (vec a 0); let c := 𝒞.q (vec 0 (vec a 0))
  have rc : move 𝒞 S r = c ∧ move 𝒞 S c = r := by
    constructor <;> refine Flag.ext fun t => (𝒞.move_q _ _ t hS).trans ?_ <;> congr 2 <;> ext (_ | _ | _) <;> rfl
  have far : B⁻¹ ≤ dist c r := inv_le_dist p (𝒞.integrable_q _) (𝒞.integrable_q _) ((𝒞.fourth_q _).trans (by simpa [n]))
    ((𝒞.fourth_q _).trans (by simpa [n])) (by simp [c, r, d2_sq, norm_q, 𝒞.pair_q, n]; norm_num)
  have source : dist (move 𝒞 (S * J * S) r) r ≤ dist (move 𝒞 J (𝒞.q (vec (-a) 0))) (𝒞.q (vec (-a) 0)) := by
    have total : move 𝒞 J (𝒞.q (vec a (vec a 0))) = 𝒞.q (vec a (vec a 0)) :=
      Flag.ext fun t => gate_act_eq_self_of_dependsOn e 𝒞 t (J := Set.range .inl) (by simp +contextual [DependsOn, comp_def]) (by simp)
    have : c = 𝒞.q (vec (-a) 0 + vec a (vec a 0)) := congrArg _ (by ext (_ | _) <;> simp)
    rw [move_mul, move_mul, rc.1, ← rc.2, dist_move, this, q_add, move_add, total]; apply dist_add_le
  have u := dist_move_mul 𝒞 J (S * J * S * J) r
  rw [three, rc.1] at u
  simp only [neg]; by_contra! h
  linarith [h a rfl, h (-a) (by simp), dist_move_mul 𝒞 (S * J * S) J r]

end GaussianFoundations.Theta.Marks
