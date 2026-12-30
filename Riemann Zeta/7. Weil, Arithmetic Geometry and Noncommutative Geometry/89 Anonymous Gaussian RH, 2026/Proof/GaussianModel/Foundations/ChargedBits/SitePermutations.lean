-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.Automorphisms
import GaussianModel.Foundations.ChargedBits.PreservedSubspaces
import GaussianModel.Foundations.Classes.GeneratedClasses

noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open Lin.Sub Equiv Filter
variable {L : Lin} [Ranked L] [Degrees L] {ι : Type} [Finite ι]

/-- Construction for site permutations in terms of `Lin`, `Ranked`. -/
abbrev Deg.ofDegrees : Deg (Degrees.divisors L) L where
  Bd := Bdl
  dg := deg
  degree_bot₂ := deg_bot
  degreeUnit := by simp
  degree_fibre := deg_fibre
  degreeAdd _ _ _ _ := deg_add_const ..
  degree_local F D E U V X u v d _ := by
    have := vol_local F u v d X
    rw [show F + D + E = D + (E + F) by abel, add_comm F, add_comm F] at this
    simp only [deg, Pi.add_def] at this ⊢; linarith

/-- Construction for site permutations used in `TestsBoundedBy.Germ.keeps`, `TestsBoundedBy.Germ.lives_iff`. -/
def stabilizerSubring (X : L.Sub ι) : Subring (AddMonoid.End L.M) where
  carrier := {a | ∀ x ∈ X, (fun i => a (x i)) ∈ X}
  zero_mem' _ _ := zero_mem X
  one_mem' _ := id
  neg_mem' h x m := neg_mem (h x m)
  add_mem' h h' x m := add_mem (h x m) (h' x m)
  mul_mem' h h' x m := h _ (h' x m)

/-- Construction for site permutations used in `TestsBoundedBy.Germ.Lives`. -/
def kept (a : AddMonoid.End L.M) : Class L where
  Mem X := a ∈ stabilizerSubring X
  top _ _ := trivial
  inf h h' x m := ⟨h x m.1, h' x m.2⟩
  map {_ _ _ _ f _} h := by rintro _ ⟨x, m, rfl⟩; exact ⟨_, h x m, funext (f.app_natural a x)⟩
  comap {_ _ _ _ f _} h x m := by rw [Lin.Sub.mem_comap]; convert h _ m; exact f.app_natural a x _

/-- Predicate for site permutations used in `TestsBoundedBy.mor_zero`, `TestsBoundedBy.Germ.exists_approx`. -/
def Mor (a : AddMonoid.End L.M) (D : L.Div) : Prop := ∃ G, IsGraph G a ∧ Bdl G ∧ 0 ≤ deg (Sum.elim (fun _ => 0) fun _ => D) G

theorem mor_zero {a : AddMonoid.End L.M} : Mor a 0 ↔ a ∈ ends Neutral := exists_congr fun G => by simp [neutral_iff_le]

variable (L) in
/-- Structure for site permutations with fields including `gen`, `mono`, `comm`, `mor`. See `TestsBoundedBy.Germ.keeps`. -/
structure Germ where
  /-- Field of `Germ` used by `TestsBoundedBy.Germ.gen_le`, `TestsBoundedBy.Germ.gen_mem`. -/
  gen : Finset Site → Set (AddMonoid.End L.M)
  mono : Monotone gen
  comm {I J a b} : Disjoint I J → a ∈ gen I → b ∈ gen J → Commute a b
  mor {I a} : a ∈ gen I → ∃ D, Mor a D
  /-- Field of `Germ` used by `TestsBoundedBy.Germ.lives_emb`, `TestsBoundedBy.Germ.emb_congr`. -/
  θ : finitary →* Auto L
  θ_mem {I} {σ : finitary} : (∀ s ∉ I, σ.1 s = s) → (θ σ).1.1 ∈ Subring.closure (gen I)
  conj {I a} (σ : finitary) : a ∈ gen I → ∃ b ∈ gen (I.image σ.1), (θ σ).1.1 * a = b * (θ σ).1.1

namespace Germ
variable (W : Germ L) {I J : Finset Site} {X : L.Sub ι} {a : AddMonoid.End L.M}

/-- `⨆ I, .closure (W.gen I)`, as used in `TestsBoundedBy.Germ.mem_ring`, `TestsBoundedBy.Germ.gen_mem`. -/
def ring : Subring (AddMonoid.End L.M) := ⨆ I, .closure (W.gen I)

theorem mem_ring : a ∈ W.ring ↔ ∃ I, a ∈ Subring.closure (W.gen I) :=
  Subring.mem_iSup_of_directed (Monotone.directed_le fun _ _ l => Subring.closure_mono (W.mono l))

theorem gen_mem (h : a ∈ W.gen I) : a ∈ W.ring := W.mem_ring.2 ⟨I, Subring.subset_closure h⟩

/-- Construction for site permutations used in `TestsBoundedBy.Germ.exists_approx`. -/
abbrev rules (test : ℕ → W.ring) (weight : ℕ → NNReal) : Rules where
  𝒟 := Degrees.divisors L
  R := W.ring
  on I a := a.1 ∈ Subring.closure (W.gen I)
  exists_on a := W.mem_ring.1 a.2
  mor a := Mor a.1
  mem_closure a := by
    have : W.ring ≤ (Subring.closure {a : W.ring | ∃ D, Mor a.1 D}).map W.ring.subtype :=
      iSup_le fun I => Subring.closure_le.2 fun a m => ⟨⟨a, W.gen_mem m⟩, Subring.subset_closure (W.mor m), rfl⟩
    obtain ⟨b, m, e⟩ := this a.2; exact Subtype.ext e ▸ m
  swap s t := ⟨(W.θ ⟨swap s t, _, swap_fix s t⟩).1.1, W.mem_ring.2 ⟨_, W.θ_mem (swap_fix s t)⟩⟩
  test
  weight

/-- `⨅ (J) (_ : Disjoint J I) (a ∈ W.gen J), kept a`, as used in `TestsBoundedBy.Germ.keeps`, `TestsBoundedBy.Germ.gen_le`. -/
def Lives (I : Finset Site) : Class L := ⨅ (J) (_ : Disjoint J I) (a ∈ W.gen J), kept a

variable {W}

theorem lives_iff : W.Lives I X ↔ ∀ J, Disjoint J I → ∀ a ∈ W.gen J, a ∈ stabilizerSubring X := by simp [Lives, kept]
theorem lives_mono (h : W.Lives I X) (l : I ⊆ J) : W.Lives J X := lives_iff.2 fun K d => lives_iff.1 h K (d.mono_right l)
theorem keeps (h : W.Lives I X) (d : Disjoint J I) : Subring.closure (W.gen J) ≤ stabilizerSubring X := Subring.closure_le.2 (lives_iff.1 h J d)

theorem lives_emb (h : W.Lives I X) (σ) : W.Lives (I.image σ.1) ((W.θ σ).emb X) := lives_iff.2 fun J d a m x k => by
  obtain ⟨b, m, e⟩ := W.conj σ⁻¹ m
  rw [← (W.θ σ⁻¹).mem_emb, ← Auto.emb_mul, ← map_mul, inv_mul_cancel, W.θ.map_one, Auto.emb_one] at k ⊢
  convert lives_iff.1 h _ (Finset.disjoint_left.2 (Finset.forall_mem_image.2 fun s j i =>
    Finset.disjoint_left.1 d j (Finset.mem_image.2 ⟨_, i, by simp⟩))) b m _ k using 2
  exact congr($e _)

theorem emb_congr (h : W.Lives I X) {σ τ : finitary} (e : ∀ s ∈ I, σ.1 s = τ.1 s) : (W.θ σ).emb X = (W.θ τ).emb X := by
  obtain ⟨J, f⟩ := (τ⁻¹ * σ).2
  rw [← mul_inv_cancel_left τ σ, map_mul, Auto.emb_mul,
    (W.θ (τ⁻¹ * σ)).emb_eq (keeps h (Finset.sdiff_disjoint (s := I) (t := J)) (W.θ_mem fun s m => ?_)) le_rfl]
  by_cases i : s ∈ I; exacts [by simp [e s i], f s (by simpa [i] using m)]

theorem gen_le (I) : Subring.closure (W.gen I) ≤ ends (Bdl ⊓ W.Lives I) := Subring.closure_le.2 fun _ m =>
  let ⟨_, G, g, b, _⟩ := W.mor m
  ⟨G, g, b, lives_iff.2 fun _ d c k _ h => (g _).2 (congr($((W.comm d k m).eq) _).symm.trans (congrArg c ((g _).1 h)))⟩

variable (W)

theorem exists_approx (test weight) : ∃ A : Approx (W.rules test weight), Err A.L 0 ∧
    (∀ {a D}, Mor (Subtype.val a) D → 0 ≤ dg (Sum.elim (fun _ => 0) fun _ => D) (A.graph a)) ∧
      ∀ (a : W.ring) (X : L.Sub Unit), (∀ x ∈ X, a.1 (x ()) = 0) → rk X ≤ rk ((A.graph a).comap .inl) := by
  obtain ⟨C, mem⟩ : ∃ C : Class L, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, C X ↔ ∃ I, W.Lives I X :=
    ⟨_, Class.iSup_apply (Monotone.directed_le fun _ _ l _ _ _ h => lives_mono h l)⟩
  choose k fin e using fun g => exists_swaps g (· ∈ finitary) (one_mem _) fun s t _ _ _ => mul_mem ⟨_, swap_fix s t⟩
  let π (σ : finitary) := restrictEmb C (W.θ σ).emb fun h => let ⟨_, l⟩ := mem.1 h; mem.2 ⟨_, lives_emb l σ⟩
  have ev {ι : Type} [Finite ι] {X : C.lin.Sub ι} {I} (g : Perm Site) (σ : finitary) (l : W.Lives I (C.incl X)) (h : ∀ s ∈ I, σ.1 s = g s) :
      ∀ᶠ J in atTop, π ⟨_, fin g J⟩ X = π σ X :=
    (eventually_ge_atTop I).mono fun J m => C.incl_eq_iff.1 (emb_congr l fun s i => (e g J s (.inl (m i))).trans (h s i).symm)
  choose p hp using fun g => exists_emb (l := atTop) (fun J => π ⟨_, fin g J⟩) fun X =>
    let ⟨I, l⟩ := mem.1 (C.incl_mem X); ⟨_, ev g ⟨_, fin g I⟩ l fun s m => e g I s (.inl m)⟩
  have eq {ι : Type} [Finite ι] {X : C.lin.Sub ι} {I} {g : Perm Site} (σ : finitary) (l : W.Lives I (C.incl X)) (h : ∀ s ∈ I, σ.1 s = g s) :
      C.incl (p g X) = (W.θ σ).emb (C.incl X) := let ⟨_, a, b⟩ := ((hp g X).and (ev g σ l h)).exists; congr(C.incl $(a.symm.trans b))
  have ex (g : Perm Site) (I : Finset Site) : ∃ σ : finitary, ∀ s ∈ I, σ.1 s = g s := ⟨⟨_, fin g I⟩, fun s m => e g I s (.inl m)⟩
  have fix {ι : Type} [Finite ι] {X : C.lin.Sub ι} {I} (l : W.Lives I (C.incl X)) (g : Perm Site) (h : ∀ s ∈ I, g s = s) : p g X = X := by
    simpa using eq (g := g) 1 l fun s m => (h s m).symm
  choose supp lives using fun (ι : Type) (_ : Finite ι) (X : C.lin.Sub ι) => mem.1 (C.incl_mem X)
  let _ : Sited C.lin := ⟨p, fun X => fix (lives _ _ X) 1 fun _ _ => rfl, fun g h X => by
    obtain ⟨τ, b⟩ := ex h (supp _ _ X)
    obtain ⟨σ, a⟩ := ex g ((supp _ ‹_› X).image τ.1)
    have y := eq τ (lives _ _ X) b
    rw [← C.incl_eq_iff, eq σ (y ▸ lives_emb (lives _ _ X) τ) a, y, ← Auto.emb_mul, ← map_mul]
    exact eq _ (lives _ _ X) fun s m => (a _ (Finset.mem_image_of_mem _ m)).trans (congrArg g (b s m)),
    fun X => ⟨_, Finset.countable_toSet _, fix (lives _ _ X)⟩⟩
  let _ := Deg.ofDegrees (L := L)
  let _ : Deg (Degrees.divisors L) C.lin := .comap C.emb
  have sym {ι : Type} [Finite ι] g (X : C.lin.Sub ι) (h : Bdl (C.incl X)) : Bdl (C.incl (p g X)) ∧ ∀ D, deg D (C.incl (p g X)) = deg D (C.incl X) := by
    rw [eq _ (lives _ _ X) (ex g _).choose_spec]; exact ⟨Auto.isBundle_emb _ h, fun D => Auto.deg_emb _ D h⟩
  have : Symmetric C.lin := ⟨fun g X h => (sym g X h).1, fun g D X h => (sym g X h).2 D⟩
  have gr (a : W.ring) : ∃ G : Graph C.lin, IsGraph (C.incl G) a.1 ∧ Bdl (C.incl G) :=
    let ⟨I, m⟩ := W.mem_ring.1 a.2; let ⟨G, g, b, l⟩ := gen_le I m; ⟨C.toLin G (mem.2 ⟨I, l⟩), g, b⟩
  choose G g b using gr
  refine ⟨{
    L := C.lin, graph := G, rep := ⟨W.ring.subtype, g⟩, bd_graph := b
    on_graph := fun {I a} h => ⟨I, le_rfl, I.countable_toSet, fix ((g a).of_ends (gen_le I h)).2⟩
    far := fun X I a h => ⟨supp _ ‹_› X, Finset.countable_toSet _, fun k d => ?_⟩
    swaps := fun s t X => (sends_emb C.emb).1 ((g _).sends.2 fun x m => ?_) },
    fun {_ _ X} h => ?_, fun ⟨_, x, _, d⟩ => (x.unique (g _) ▸ d :), fun a X h => rk_mono (b := (C.incl (G a)).comap .inl) fun x m => ?_⟩
  · obtain ⟨σ, e⟩ := ex k⁻¹ (supp _ ‹_› X)
    rw [← sends_emb (perm k⁻¹), perm_inv_perm, ← sends_emb C.emb]
    refine (g a).sends.2 (keeps (eq σ (lives _ _ X) e ▸ lives_emb (lives _ _ X) σ : W.Lives _ (C.incl (p k⁻¹ X))) ?_ h)
    exact Finset.disjoint_right.2 (Finset.forall_mem_image.2 fun s m i => d _ i (by simpa [e s m]))
  · show _ ∈ C.incl (p _ X)
    rw [eq ⟨swap s t, _, swap_fix s t⟩ (lives _ _ X) fun _ _ => rfl]; exact (Auto.mem_emb _).2 m
  · show deg _ (C.incl X) ≤ _; simpa using ht_nonneg (L := L) h
  · simpa [g a _] using h x m

end Germ
end GaussianFoundations.TestsBoundedBy
