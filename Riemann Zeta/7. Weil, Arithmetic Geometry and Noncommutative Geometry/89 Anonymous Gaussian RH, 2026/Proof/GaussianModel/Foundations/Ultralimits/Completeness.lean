-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ultralimits.Defs
import GaussianModel.Foundations.Ultralimits.Diagonal
import GaussianModel.Foundations.Ultralimits.Quotient

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology
variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {L L' : I → Lin} [∀ i, Ranked (L i)] [∀ i, Ranked (L' i)]
  {K K' : Lin} [Ranked K] [Ranked K'] {P Q : Families L} {P' : Families L'}

theorem Ultra.exists (𝒰 : Ultrafilter I) (L : I → Lin) [∀ i, Ranked (L i)] : ∃ (K : Lin) (_ : Ranked K), Nonempty (Ultra 𝒰 L K) := by
  have (ι : Type) [Finite ι] (X : (Lin.product L).Sub ι) : ∃ a, Tendsto (fun i => rk (term i X)) 𝒰 (𝓝 a) :=
    ((isCompact_Icc (a := (0 : ℝ)) (b := Nat.card ι)).ultrafilter_le_nhds' (𝒰.map fun i => rk (term i X))
      (univ_mem' (f := 𝒰.toFilter) fun i => ⟨rk_nonneg _, rk_le_card _⟩)).imp fun _ h => h.2
  choose r t using this
  obtain ⟨K, _, φ, s, e⟩ := Prerank.exists_quotient (L := .product L) ⟨r _, tendsto_nhds_unique (t ..) (by simp),
    fun f X => tendsto_nhds_unique ((t ..).add (t ..)) (by simpa [rk_exact] using t _ X),
    fun h => le_of_tendsto_of_tendsto' (t ..) (t ..) fun i => by gcongr⟩
  exact ⟨K, ‹_›, fun X => φ (family X), fun Y => let ⟨X, h⟩ := s Y; ⟨fun i => term i X, by simpa⟩, by simp [← inf_family],
    by simp [← map_family], by simp [← comap_family], fun {_ _ X} _ => by simpa [e] using t _ (family X)⟩

/-- `(Ultra.exists 𝒰 L).choose`, as used in `ultra`, `Places.Thin.Fresh.lin`. -/
def Ultraproduct (𝒰 : Ultrafilter I) (L : I → Lin) [∀ i, Ranked (L i)] : Lin := (Ultra.exists 𝒰 L).choose

instance : Ranked (Ultraproduct 𝒰 L) := (Ultra.exists 𝒰 L).choose_spec.choose

/-- `(Ultra.exists 𝒰 L).choose_spec.choose_spec.some`, as used in `Places.Thin.Fresh.Λ`. -/
def ultra (𝒰 : Ultrafilter I) (L : I → Lin) [∀ i, Ranked (L i)] : Ultra 𝒰 L (Ultraproduct 𝒰 L) :=
  (Ultra.exists 𝒰 L).choose_spec.choose_spec.some

/-- Predicate for completeness used in `Families.closed_top`, `Families.Closed.inf`. -/
def Families.Closed (P : Families L) (𝒰 : Ultrafilter I) : Prop :=
  ∀ {ι : Type} [Finite ι] (X : ℕ → ∀ i, (L i).Sub ι) (k : I → ℕ), (∀ n, P (X n)) →
    (∀ ε > 0, ∃ n, ∀ᶠ i in 𝒰, dist (X (k i) i) (X n i) ≤ ε) → P fun i => X (k i) i

theorem Families.closed_top : (⊤ : Families L).Closed 𝒰 := fun _ _ _ _ => trivial

theorem Families.Closed.inf (h : P.Closed 𝒰) (h' : Q.Closed 𝒰) : (P ⊓ Q).Closed 𝒰 := fun X k m a =>
  ⟨h X k (fun n => (m n).1) a, h' X k (fun n => (m n).2) a⟩

theorem Families.closed_of_approx
    (h : ∀ {ι : Type} [Finite ι] (X : ∀ i, (L i).Sub ι), (∀ ε > 0, ∃ Y, P Y ∧ ∀ᶠ i in 𝒰, dist (X i) (Y i) ≤ ε) → P X) : P.Closed 𝒰 :=
  fun X _ m a => h _ fun ε p => let ⟨n, h⟩ := a ε p; ⟨X n, m n, h⟩

namespace UltraOn
variable (Λ : UltraOn 𝒰 P K) {X : ∀ i, (L i).Sub ι}

include Λ in
theorem complete [Unbounded (𝒰 : Filter I)] (c : P.Closed 𝒰) : Complete K := by
  refine ⟨Metric.complete_of_convergent_controlled_sequences (fun n => 1 / (n + 1)) (fun _ => by positivity) fun Y h => ?_⟩
  choose X m e using fun n => Λ.surjective (Y n)
  obtain ⟨k, t, hk⟩ := exists_slow (l := 𝒰) (p := fun k i => ∀ n ≤ k, dist (X k i) (X n i) ≤ 1 / (n + 1)) fun k =>
    (Set.finite_Iic k).eventually_all.2 fun n l => (Λ.tendsto_dist (m k) (m n)).eventually_le_const (by rw [e, e]; exact h n k n l le_rfl)
  have near (n : ℕ) : ∀ᶠ i in 𝒰, dist (X (k i) i) (X n i) ≤ 1 / (n + 1) := by
    filter_upwards [hk, t.eventually_ge_atTop n] with i h l using h _ le_rfl n l
  have m' := c X k m fun ε p => (exists_nat_one_div_lt p).imp fun n l => (near n).mono fun _ h => h.trans l.le
  exact ⟨Λ.lim fun i => X (k i) i, tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [dist_comm, ← e]; exact le_of_tendsto (Λ.tendsto_dist m' (m n)) (near n)) tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- Construction for completeness used in `UltraOn.exists_restrict`. -/
def image (Q : Families L) : Class K where
  Mem Y := ∃ X, P X ∧ Q X ∧ Λ.lim X = Y
  top := ⟨_, P.top, Q.top, Λ.lim_top⟩
  inf := by rintro _ _ _ _ ⟨X, p, q, rfl⟩ ⟨Y, p', q', rfl⟩; exact ⟨_, P.inf p p', Q.inf q q', Λ.lim_inf p p'⟩
  map := by rintro _ _ _ _ f _ ⟨X, p, q, rfl⟩; exact ⟨_, P.map p, Q.map q, Λ.lim_map f p⟩
  comap := by rintro _ _ _ _ f _ ⟨X, p, q, rfl⟩; exact ⟨_, P.comap p, Q.comap q, Λ.lim_comap f p⟩

theorem exists_restrict (h : ∀ {ι : Type} [Finite ι] (X : ∀ i, (L i).Sub ι), Q X → P X) : ∃ Λ' : UltraOn 𝒰 Q (Λ.image Q).lin,
    ∀ {ι : Type} [Finite ι] (X : ∀ i, (L i).Sub ι), Q X → (Λ.image Q).incl (Λ'.lim X) = Λ.lim X := by
  have (ι : Type) [Finite ι] (X : ∀ i, (L i).Sub ι) : ∃ Y, Q X → (Λ.image Q).incl Y = Λ.lim X := by
    by_cases q : Q X
    exacts [⟨(Λ.image Q).toLin _ ⟨X, h X q, q, rfl⟩, fun _ => rfl⟩, ⟨⊤, (absurd · q)⟩]
  choose F e using this
  refine ⟨⟨F _, fun Y => ?_, fun q q' => ?_, fun f X q => ?_, fun f X q => ?_, fun q => ?_⟩, e _⟩
  · obtain ⟨X, -, q, l⟩ := (Λ.image Q).incl_mem Y
    exact ⟨X, q, by rw [← Class.incl_eq_iff, e _ _ q, l]⟩
  · rw [← Class.incl_eq_iff, e _ _ (Q.inf q q')]; simp [e, h, q, q']
  · rw [← Class.incl_eq_iff, e _ _ (Q.map q)]; simp [e, h, q]
  · rw [← Class.incl_eq_iff, e _ _ (Q.comap q)]; simp [e, h, q]
  · rw [← Class.rk_incl, e _ _ q]; exact Λ.tendsto_rk (h _ q)

protected theorem «exists» (𝒰 : Ultrafilter I) (P : Families L) : ∃ (K : Lin) (_ : Ranked K), Nonempty (UltraOn 𝒰 P K) :=
  ⟨_, _, ((ultra 𝒰 L).exists_restrict (Q := P) fun _ _ => trivial).nonempty⟩

/-- Construction for completeness used in `UltraOn.limSpec_apply`. -/
def limSpec {J : Lin} [Ranked J] (φ : ∀ i, Spec J (L i)) (h : ∀ {ι : Type} [Finite ι] (X : J.Sub ι), P fun i => φ i X) : Spec J K where
  toFun X := Λ.lim fun i => φ i X
  map_top := by simp
  map_bot := by simp
  le_comap {_ _ _ _ f X Y} l := Λ.lim_comap f (h Y) ▸ Λ.lim_mono (h X) (P.comap (h Y)) (.of_forall fun i => (φ i).le_comap l)
  rk_eq X := tendsto_nhds_unique (Λ.tendsto_rk (h X)) (by simp)

@[simp] theorem limSpec_apply {J : Lin} [Ranked J] (φ : ∀ i, Spec J (L i)) (h) (X : J.Sub ι) : Λ.limSpec φ @h X = Λ.lim fun i => φ i X := rfl

theorem exists_spec (Λ' : UltraOn 𝒰 P' K') (φ : ∀ i, Spec (L i) (L' i))
    (h : ∀ {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι}, P X → P' fun i => φ i (X i)) :
    ∃ ψ : Spec K K', ∀ {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι}, P X → ψ (Λ.lim X) = Λ'.lim fun i => φ i (X i) := by
  have (ι : Type) [Finite ι] (Y : K.Sub ι) : ∃ Z, ∀ X, P X → Λ.lim X = Y → Z = Λ'.lim fun i => φ i (X i) := by
    obtain ⟨Y, q, rfl⟩ := Λ.surjective Y
    exact ⟨_, fun X p e => (Λ'.lim_eq_iff (h q) (h p)).2 <|
      squeeze_zero (fun _ => dist_nonneg) (fun i => (φ i).dist_le ..) ((Λ.lim_eq_iff q p).1 e.symm)⟩
  choose F e using this
  replace e {ι : Type} [Finite ι] {X} (p : P X) := e ι _ X p rfl
  refine ⟨⟨⟨F _, fun {ι} _ => by simpa using e (ι := ι) P.top, fun {ι} _ => by simpa using e (ι := ι) P.bot, ?_⟩, fun X => ?_⟩, e⟩
  · intro ι κ _ _ f X Y l
    obtain ⟨X, p, rfl⟩ := Λ.surjective X; obtain ⟨Y, q, rfl⟩ := Λ.surjective Y
    have r := P.inf p (P.comap (f := f) q)
    rw [← inf_eq_left.2 l, ← Λ.lim_comap f q, ← Λ.lim_inf p (P.comap q), e r, e q, ← Λ'.lim_comap f (h q)]
    exact Λ'.lim_mono (h r) (P'.comap (h q)) (.of_forall fun i => (φ i).le_comap inf_le_right)
  · obtain ⟨X, p, rfl⟩ := Λ.surjective X
    exact tendsto_nhds_unique (by simpa [e p] using Λ'.tendsto_rk (h p)) (Λ.tendsto_rk p)

theorem exists_emb (Λ' : UltraOn 𝒰 P' K') (φ : ∀ i, Emb (L i) (L' i))
    (h : ∀ {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι}, P X → P' fun i => φ i (X i)) :
    ∃ ψ : Emb K K', ∀ {ι : Type} [Finite ι] {X : ∀ i, (L i).Sub ι}, P X → ψ (Λ.lim X) = Λ'.lim fun i => φ i (X i) := by
  obtain ⟨ψ, e⟩ := Λ.exists_spec Λ' (fun i => (φ i).toSpec) h
  refine ⟨⟨⟨ψ.toLax, fun f X => ?_, fun f X => ?_⟩, ψ.rk_eq⟩, e⟩ <;> obtain ⟨X, p, rfl⟩ := Λ.surjective X
  · rw [← Λ.lim_map f p, e p, e (P.map p)]; simp [h p]
  · rw [← Λ.lim_comap f p, e p, e (P.comap p)]; simp [h p]

end UltraOn

theorem Ultra.complete [Unbounded (𝒰 : Filter I)] (Λ : Ultra 𝒰 L K) : Complete K := UltraOn.complete Λ Families.closed_top

instance [Unbounded (𝒰 : Filter I)] : Complete (Ultraproduct 𝒰 L) := (ultra 𝒰 L).complete

/-- Construction for completeness in terms of `Lin`, `Ranked`. -/
def Ultra.iterate {J : Type} {𝒱 : I → Ultrafilter J} {M : I × J → Lin} [∀ p, Ranked (M p)] (Λ : Ultra 𝒰 L K)
    (Γ : ∀ i, Ultra (𝒱 i) (fun j => M (i, j)) (L i)) : Ultra (𝒰.bind fun i => (𝒱 i).map (i, ·)) M K where
  lim X := Λ.lim fun i => (Γ i).lim fun j => X (i, j)
  surjective Z := by
    obtain ⟨Y, rfl⟩ := Λ.surjective Z
    choose X e using fun i => (Γ i).surjective (Y i)
    exact ⟨fun p => X p.1 p.2, by simp [e]⟩
  lim_inf := by simp
  lim_map := by simp
  lim_comap := by simp
  tendsto_rk {_ _ X} _ := tendsto_nhds.2 fun _ o m =>
    ((Λ.tendsto_rk _).eventually_mem (o.mem_nhds m)).mono fun i m => (Γ i).tendsto_rk (fun j => X (i, j)) (o.mem_nhds m)

end GaussianFoundations
