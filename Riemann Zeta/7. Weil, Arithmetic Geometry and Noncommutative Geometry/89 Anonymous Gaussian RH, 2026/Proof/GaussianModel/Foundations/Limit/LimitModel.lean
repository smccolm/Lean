-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.OptimalDegree
import GaussianModel.Foundations.Limit.TameProducts
import GaussianModel.Foundations.Limit.StrictConstants
import GaussianModel.Foundations.Ultralimits.Sites

noncomputable section
namespace GaussianFoundations.EquivariantLimit
open Filter Topology Lin.Sub Equiv
variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} {K : Lin} {S : Set Site}

variable (𝒰 L) in
protected theorem «exists» [∀ n, Sited (L n)] [∀ n, Degrees (L n)] [∀ n, Invariant (L n)] (pos : ∀ n, 0 < c n) :
    ∃ (K : Lin) (_ : Sited K) (_ : Degrees K), Nonempty (EquivariantLimit 𝒰 L c K) ∧ (Unbounded (𝒰 : Filter I) → Complete K) := by
  have := Families.hasSites_inf (P := tameFamilies 𝒰 L pos) fun g _ h => Tame.perm h fun _ => g
  obtain ⟨K, _, Λ, _⟩ := UltraOn.exists_sited 𝒰 (tameFamilies 𝒰 L pos ⊓ .supported L)
  obtain ⟨_, Γ, h⟩ := Λ.exists_limit pos fun {ι _ X} ⟨h, S, s, o⟩ ε e => by
    obtain ⟨C, h⟩ := h ε e
    obtain ⟨Z, h⟩ := Filter.skolem.1 h
    obtain ⟨g, A, f, a, -, z⟩ := Limit.exists_gather s fun n => on_univ (Z n)
    refine ⟨_, C, ⟨(Tame.of_ht_le (h.mono fun _ h => ⟨h.1, h.2.2⟩)).perm g, A, a, z⟩, h.mono fun n ⟨b, h⟩ => ?_⟩
    rw [← On.fixed (o n) (f n)]; simpa [ht_perm, b] using h
  refine ⟨K, _, _, ⟨Γ, fun g X Y t => ?_, fun Y => ?_, fun s o t => ⟨_, h ⟨t, _, s, o⟩⟩⟩,
    fun _ => Λ.complete (Families.Closed.inf (closed_tameFamilies pos) Families.closed_supported)⟩
  · obtain ⟨Z, p, rfl⟩ := Λ.surjective Y
    rw [← Λ.lim_perm g p]; exact (h (Families.perm_mem _ g p)).congr_dist (by simpa using t.dist_zero (h p))
  · obtain ⟨Z, p, rfl⟩ := Λ.surjective Y
    exact ⟨Z, p.2.imp fun _ => .intro (h p)⟩

variable [∀ n, Tensor (L n)] [∀ n, Degrees (L n)] [∀ n, Invariant (L n)]

theorem _root_.GaussianFoundations.Limit.exists_room [Sited K] {X' X : K.Sub ι} {Y' Y : K.Sub κ} (x' : On S X') (x : On S X) (y' : On Sᶜ Y') (y : On Sᶜ Y) :
    ∃ A B F : Set Site, On A X' ∧ On A X ∧ On B Y' ∧ On B Y ∧ A ⊆ F ∧ B ⊆ Fᶜ ∧ (F \ A).Infinite ∧ (Fᶜ \ B).Infinite := by
  obtain ⟨T, t, a', a, b', b⟩ := Site.exists_large ((eventually_on X').and <| (eventually_on X).and <| (eventually_on Y').and (eventually_on Y))
  obtain ⟨F, f, i, d⟩ := Limit.exists_infinite t
  obtain ⟨G, -, j, e⟩ := Limit.exists_infinite (t.union f)
  exact ⟨_, _, S ∩ T ∪ F, On.inter x' a', On.inter x a, On.inter y' b', On.inter y b, by grind, by grind, i.mono (by grind), j.mono (by grind)⟩

variable [∀ n, PreModel₂ (L n)]

/-- Construction for limit model in terms of `Lin`, `Tensor`. -/
abbrev world [Sited K] [Degrees K] [Complete K] (Λ : EquivariantLimit 𝒰 L c K) [Λ.Diagonal] : World K where
  toInvariant := Λ.invariant
  exists_packing ι _ _ := (Λ.strict_packing fun _ => PreModel₂.exists_packing ι).imp fun _ h => ⟨h.1, Λ.strict_le h.2⟩
  rk_tens {ι κ _ _ S A B} x y := by
    obtain ⟨_, _, F, -, x, -, y, l, l', i, j⟩ := Limit.exists_room x x y y
    obtain ⟨X, h⟩ := Λ.exists_to A; obtain ⟨Y, k⟩ := Λ.exists_to B
    obtain ⟨_, h, x⟩ := Λ.exists_move h x l i; obtain ⟨_, k, y⟩ := Λ.exists_move k y l' j
    exact tendsto_nhds_unique ((h.tens k).tendsto_rk.congr fun n => Tensor.rk_tens (x n) (y n)) (h.tendsto_rk.mul k.tendsto_rk)
  deg_tens {ι κ _ _} D E {S A B} x y a b := by
    obtain ⟨_, _, F, -, x, -, y, l, l', i, j⟩ := Limit.exists_room x x y y
    obtain ⟨X, h, x⟩ := Λ.exists_best_on a x l i; obtain ⟨Y, k, y⟩ := Λ.exists_best_on b y l' j
    have t := h.span h k k x x y y (by simp) (by simp)
    simp only [sup_idem] at t
    refine tendsto_nhds_unique (t.tendsto_deg _) ?_
    simpa only [map_add, fun n => PreModel₂.deg_tens (fun i => Λ.term n (D i)) (fun i => Λ.term n (E i)) (x n) (y n) (h.bdl n) (k.bdl n),
      add_div, mul_div_assoc] using (k.lim.tendsto_rk.mul (h.tendsto_deg D)).add (h.lim.tendsto_rk.mul (k.tendsto_deg E))
  slopes_tens {ι κ _ _} D E {S A' A B' B} x' x y' y a' a b' b lA lB := by
    intro F
    obtain ⟨_, _, T, x', x, y', y, l, l', i, j⟩ := Limit.exists_room x' x y' y
    obtain ⟨X', X, h', h, lX, x', x⟩ := Λ.exists_recovering a' a lA x' x l i
    obtain ⟨Y', Y, k', k, lY, y', y⟩ := Λ.exists_recovering b' b lB y' y l' j
    have t {X Y} {A : K.Sub ι} {B : K.Sub κ} (h : Λ.Best X A) (k : Λ.Best Y B) (x : ∀ n, On T (X n)) (y : ∀ n, On Tᶜ (Y n)) :
        Λ.Best (fun n => (X n).tens (Y n)) (A.tens B) := by simpa using h.span h k k x x y y (by simp) (by simp)
    have s := h'.span h k' k x' x y' y lX lY
    have key n := PreModel₂.slopes_tens (fun i => Λ.term n (D i)) (fun i => Λ.term n (E i)) (x' n) (x n) (y' n) (y n)
      (h'.bdl n) (h.bdl n) (k'.bdl n) (k.bdl n) (lX n) (lY n)
    simp only [← map_add] at key
    refine ⟨tendsto_nhds_unique (s.tendsto_deg F) (((((t h' k x' y).tendsto_deg F).add ((t h k' x y').tendsto_deg F)).sub
      ((t h' k' x' y').tendsto_deg F)).congr fun n => by linear_combination -(key n).1 / c n), fun a b p q Z z l l' => ?_⟩
    refine le_of_forall_pos_le_add fun ε e => ?_
    obtain ⟨δ, d, _⟩ := exists_pos_mul_lt e (rk B - rk B' + (rk A - rk A'))
    refine (s.slopesNear (t h k x y) (a := a + b) (fun n => sup_le (tens_mono (lX n) le_rfl) (tens_mono le_rfl (lY n)))
      (((k.lim.tendsto_rk.sub k'.lim.tendsto_rk).add (h.lim.tendsto_rk.sub h'.lim.tendsto_rk)).mul_const δ) ?_ Z z l l').trans (by linarith)
    filter_upwards [Λ.eventually_slopesNear h' h.lim (D := D) (a := a) (by simpa [SlopesNear, SlopesLe] using p) d,
      Λ.eventually_slopesNear k' k.lim (D := E) (a := b) (by simpa [SlopesNear, SlopesLe] using q) d] with n p q
    convert (key n).2 _ _ _ _ p q using 1 <;> ring

variable (𝒰 L) in
theorem exists_equivariantLimit [u : Unbounded (𝒰 : Filter I)] (pos : ∀ n, 0 < c n) : ∃ (K : Lin) (_ : World K), Nonempty (EquivariantLimit 𝒰 L c K) := by
  obtain ⟨K, _, _, ⟨Λ⟩, h⟩ := EquivariantLimit.exists 𝒰 L pos
  have := h u
  have : Λ.Diagonal := ⟨u⟩
  exact ⟨K, Λ.world, ⟨Λ⟩⟩

end GaussianFoundations.EquivariantLimit
