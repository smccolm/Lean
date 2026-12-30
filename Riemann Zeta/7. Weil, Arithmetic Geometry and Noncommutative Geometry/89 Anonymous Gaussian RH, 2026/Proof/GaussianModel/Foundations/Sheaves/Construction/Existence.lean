-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Construction.FormalImages

noncomputable section
namespace GaussianFoundations.Sheaf.Build
open Lin.Sub
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ]

/-- Construction for existence used in `Sheaf.Build.incl_formalIdeal`, `Sheaf.Build.formal_of`. -/
def formalIdeal (V : L.Div) : (presented L).lin.Sub Unit := formal (.of ⊤ Bdl.top fun _ => V ⊔ 0)

@[simp] theorem incl_formalIdeal (V : L.Div) : (presented L).incl (formalIdeal V) = order (V ⊔ 0) := by simp [formalIdeal, image]

theorem euler_of (X : L.Sub ι) (b V n) : euler (formal (.of X b V n)) = -deg (fun i => -V i) X := by simp [euler_formal, Pres.euler, Pres.K, deg_bot]

theorem formal_of {X : L.Sub ι} {V : ι → L.Div} (b n) : (formal (.of X b) ⊓ box fun i => formalIdeal (V i)) = formal (.of X b V n) :=
  (presented L).incl_eq_iff.1 (by simp [image, n])

theorem euler_ideal_inf (V V' : L.Div) : euler (formalIdeal (V ⊔ V')) = euler (formalIdeal V ⊓ formalIdeal V') := by
  let p : Pres L Unit := (Pres.of ⊤ Bdl.top fun _ => V ⊔ 0).fibre (1 : Mat Unit Unit) (.of ⊤ Bdl.top fun _ => V' ⊔ 0)
  have e : formalIdeal V ⊓ formalIdeal V' = formal p := by rw [formal_fibre, comap_one]; rfl
  have x : p.X = ker (.fst - .snd) := by ext; simp [p, sub_eq_zero]; exact eq_comm
  have k : p.K = ⊥ := by ext; simp +contextual [p, funext_iff, sub_eq_zero]; grind
  have d : (fun k => -p.V k) = Sum.elim (fun _ => -(V ⊔ 0)) fun _ => -(V' ⊔ 0) := funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have v := Degrees.vol_add (fun _ => 0) (-(V ⊔ V' ⊔ 0)) (⊤ : L.Sub Unit)
  rw [e, euler_formal p, Pres.euler, k, deg_bot, x, d, deg, Degrees.vol_diagonal, Neutral.ht_eq (by in_class), formalIdeal, euler_of, deg,
    ← neg_sup, ← sup_sup_distrib_right]
  simp_all [Degrees.vol_zero, Degrees.ht_top]

theorem nonempty_core (L : Lin) [World L] : Nonempty (Core L) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_sat (L := L)
  have anti {ι : Type} [Finite ι] {A B : (presented L).lin.Sub ι} (l : A ≤ B) (s : σ B ≤ σ A) : euler B ≤ euler A := by
    obtain ⟨p, rfl⟩ := exists_formal A
    obtain ⟨q, rfl⟩ := exists_formal B
    simp only [hσ, euler_formal] at s ⊢; exact (factors l).euler_le s
  obtain ⟨N, hN⟩ := exists_null (fun A => toLex (rk (σ A), -euler A))
    (fun f A => by rw [← toLex_add, Prod.mk_add_mk, ← neg_add, euler_exact]; simp [rk_exact])
    fun l => Prod.Lex.toLex_le_toLex'.2 ⟨rk_mono (σ.mono l), fun e => neg_le_neg (anti l (eq_of_le_of_rk_le (σ.mono l) e.ge).ge)⟩
  obtain ⟨Q, π, onto, hπ⟩ := N.exists_quotient
  have le {ι : Type} [Finite ι] (A B : (presented L).lin.Sub ι) : π A ≤ π B ↔ σ A ≤ σ B ∧ euler (A ⊓ B) = euler A := by
    rw [hπ, hN, toLex_inj, Prod.mk.injEq, neg_inj, ← excess_eq_zero₂, excess_eq_rank_sub_rank_inf₂, sub_eq_zero, Hom.map_inf, eq_comm]
  obtain ⟨s, hs⟩ := π.exists_hom onto σ fun A B h => ((le A B).1 h).1
  obtain ⟨H, hH⟩ : ∃ H : ∀ {ι : Type} [Finite ι], Q.Sub ι → ℝ, ∀ {ι : Type} [Finite ι] (A : (presented L).lin.Sub ι), H (π A) = euler A :=
    ⟨fun F => euler (onto F).choose, fun A => by
      have e := (onto (π A)).choose_spec
      dsimp only; rw [← ((le ..).1 e.le).2, inf_comm, ((le ..).1 e.ge).2]⟩
  have twist {ι : Type} [Finite ι] {X : L.Sub ι} {V : ι → L.Div} (b n) :
      (π (formal (.of X b)) ⊓ box fun i => π (formalIdeal (V i))) = π (formal (.of X b V n)) := by rw [← formal_of b n]; simp
  exact ⟨{
    lin := Q
    sat := s
    sheaf X := if b : Bdl X then π (formal (.of X b)) else ⊥
    height := H
    ideal V := π (formalIdeal V)
    isBundle_sat F := by obtain ⟨A, rfl⟩ := onto F; obtain ⟨p, rfl⟩ := exists_formal A; rw [hs, hσ]; exact Bdl.map p.bdl
    sat_sheaf b := by simp [b, hs, hσ]
    le_sheaf {_ _ F X} b l := by
      obtain ⟨A, rfl⟩ := onto F; obtain ⟨p, rfl⟩ := exists_formal A
      rw [hs, hσ, map_le_iff, ← inf_eq_left] at l
      simp only [b, dite_true]
      refine π.mono (formal_le.2 (map_le_iff.2 (inf_le_left.trans ?_)))
      simpa [image] using congrArg values l
    sheaf_of_not_isBundle b := by simp [b]
    height_exact f F := by
      obtain ⟨A, rfl⟩ := onto F
      rw [show π A ⊓ ker f = π (A ⊓ ker f) by simp, ← π.map_map, hH, hH, hH, euler_exact]
    height_lt {_ _ F G} l e := by
      obtain ⟨A, rfl⟩ := onto F; obtain ⟨B, rfl⟩ := onto G
      rw [hs, hs] at e; rw [hH, hH, ← ((le A B).1 l.le).2, inf_comm]
      exact (anti inf_le_left (by simpa)).lt_of_ne fun h => l.not_ge ((le B A).2 ⟨e, h.symm⟩)
    sat_ideal V := by simp [formalIdeal, hs, hσ]
    ideal_zero := by rw [show formalIdeal (0 : L.Div) = ⊤ from (presented L).incl_eq_iff.1 (by simp), π.map_top]
    ideal_sup V V' := by
      have a {V V' : L.Div} (l : V ≤ V') : formalIdeal V' ≤ formalIdeal V :=
        (presented L).incl_le_iff.1 (by simpa only [incl_formalIdeal] using order_anti (sup_le_sup_right l 0))
      have l := le_inf (a (le_sup_left : V ≤ V ⊔ V')) (a le_sup_right)
      rw [← π.map_inf]
      exact (π.mono l).antisymm ((le ..).2 ⟨by simp [formalIdeal, hσ], by rw [inf_eq_right.2 l, euler_ideal_inf]⟩)
    height_sheaf_inf_box n b := by simp only [b, dite_true]; rw [twist b n, hH, euler_of]
    exists_image F := by
      obtain ⟨A, rfl⟩ := onto F; obtain ⟨p, rfl⟩ := exists_formal A
      refine ⟨p.κ, p.finite, p.V, p.X, p.f, p.nonneg, p.bdl, ?_⟩
      simp only [p.bdl, dite_true]; rw [twist p.bdl p.nonneg, ← π.map_map]
      exact congrArg _ ((presented L).incl_eq_iff.1 (by simp [image])) }⟩

end GaussianFoundations.Sheaf.Build
