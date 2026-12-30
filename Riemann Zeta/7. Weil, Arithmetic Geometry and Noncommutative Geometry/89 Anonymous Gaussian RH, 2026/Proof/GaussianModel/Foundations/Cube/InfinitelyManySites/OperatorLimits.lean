-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ultralimits.Completeness

noncomputable section
namespace GaussianFoundations.Cube.InfiniteSiteLimit
open Lin.Sub Filter Topology

/-- `∀ x, x ∈ G ↔ a (x (.inl ())) = x (.inr ())`, as used in `Cube.InfiniteSiteLimit.exists_graph`, `Cube.InfiniteSiteLimit.HasOperatorLimit`. -/
def IsGraph {L : Lin} (a : AddMonoid.End L.M) (G : L.Sub (Unit ⊕ Unit)) : Prop := ∀ x, x ∈ G ↔ a (x (.inl ())) = x (.inr ())

variable {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Ranked (L i)] {K : Lin} [Ranked K]
  {P : Families L} (Λ : UltraOn 𝒰 P K)

set_option maxHeartbeats 400000 in
theorem exists_extend : ∃ (Q : Families L) (Λ' : UltraOn 𝒰 Q K),
    ∀ {ι : Type} [Finite ι] {X Z : ∀ i, (L i).Sub ι}, P Z → Tendsto (fun i => dist (X i) (Z i)) 𝒰 (𝓝 0) →
      Q X ∧ Λ'.lim X = Λ.lim Z := by
  have sq {f g : I → ℝ} (t : Tendsto g 𝒰 (𝓝 0)) (l : ∀ i, f i ≤ g i) (p : ∀ i, 0 ≤ f i := by simp) := squeeze_zero p l t
  let Q : Families L := ⟨fun X => ∃ Z, P Z ∧ Tendsto (fun i => dist (X i) (Z i)) 𝒰 (𝓝 0), ⟨_, P.top, by simp⟩,
    fun ⟨_, p, t⟩ ⟨_, p', t'⟩ => ⟨_, P.inf p p', sq (by simpa using t.add t') fun _ => dist_inf_inf ..⟩,
    fun ⟨_, p, t⟩ => ⟨_, P.map p, sq t fun _ => dist_map_le ..⟩, fun ⟨_, p, t⟩ => ⟨_, P.comap p, sq t fun _ => dist_comap_le ..⟩⟩
  have (ι : Type) [Finite ι] (X : ∀ i, (L i).Sub ι) :
      ∃ Y, ∀ Z, P Z → Tendsto (fun i => dist (X i) (Z i)) 𝒰 (𝓝 0) → Y = Λ.lim Z := by
    by_cases h : Q X; swap; exact ⟨⊥, fun Z p t => (h ⟨Z, p, t⟩).elim⟩
    obtain ⟨Z, p, t⟩ := h
    exact ⟨_, fun Z' p' t' => (Λ.lim_eq_iff p p').2 (sq (by simpa using t.add t') fun i => dist_triangle_left _ _ (X i))⟩
  choose lim e using this
  refine ⟨Q, ⟨lim _, fun Y => ?_, ?_, ?_, ?_, ?_⟩, fun p t => ⟨⟨_, p, t⟩, e _ _ _ p t⟩⟩
  · obtain ⟨X, p, rfl⟩ := Λ.surjective Y; exact ⟨X, ⟨X, p, by simp⟩, e _ _ _ p (by simp)⟩
  · rintro ι _ X X' ⟨Z, p, t⟩ ⟨Z', p', t'⟩
    rw [e _ _ _ p t, e _ _ _ p' t', ← Λ.lim_inf p p']
    exact e _ _ _ (P.inf p p') (sq (by simpa using t.add t') fun _ => dist_inf_inf ..)
  · rintro ι κ _ _ f X ⟨Z, p, t⟩
    rw [e _ _ _ p t, ← Λ.lim_map f p]; exact e _ _ _ (P.map p) (sq t fun _ => dist_map_le ..)
  · rintro ι κ _ _ f X ⟨Z, p, t⟩
    rw [e _ _ _ p t, ← Λ.lim_comap f p]; exact e _ _ _ (P.comap p) (sq t fun _ => dist_comap_le ..)
  · rintro ι _ X ⟨Z, p, t⟩
    rw [e _ _ _ p t]; exact (Λ.tendsto_rk p).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => by
      rw [dist_comm, Real.dist_eq]; exact abs_rk_sub_le (X i) (Z i)) t)

/-- `∃ G, P G ∧ (∀ i, IsGraph (a i) (G i)) ∧ IsGraph b (Λ.lim G)`, as used in `Cube.InfiniteSiteLimit.HasOperatorLimit.one`, `Cube.InfiniteSiteLimit.HasOperatorLimit.mul`. -/
def HasOperatorLimit (a : ∀ i, AddMonoid.End (L i).M) (b : AddMonoid.End K.M) : Prop :=
  ∃ G, P G ∧ (∀ i, IsGraph (a i) (G i)) ∧ IsGraph b (Λ.lim G)

/-- In the treatment of operator limits, `two` denotes `.pull (Sum.elim (fun _ => j) fun _ => k)`. -/
abbrev two (j k : ι) : Mat ι (Unit ⊕ Unit) := .pull (Sum.elim (fun _ => j) fun _ => k)

theorem transfer {α β γ δ : Type} [Finite α] [Finite β] [Finite γ] [Finite δ] {X Y Z W}
    (p : P X) (f : Mat ι α) (q : P Y) (g : Mat ι β) (r : P Z) (h : Mat ι γ) (s : P W) (k : Mat ι δ)
    (H : ∀ᶠ i in 𝒰, ∀ x, f.app x ∈ X i → g.app x ∈ Y i → h.app x ∈ Z i → k.app x ∈ W i) (x) :
    f.app x ∈ Λ.lim X → g.app x ∈ Λ.lim Y → h.app x ∈ Λ.lim Z → k.app x ∈ Λ.lim W := by
  have := Λ.lim_mono (P.inf (P.comap (f := f) p) (P.inf (P.comap (f := g) q) (P.comap (f := h) r))) (P.comap (f := k) s)
    (H.mono fun i H x m => H x m.1 m.2.1 m.2.2)
  rw [Λ.lim_inf (P.comap p) (P.inf (P.comap q) (P.comap r)), Λ.lim_inf (P.comap q) (P.comap r), Λ.lim_comap _ p,
    Λ.lim_comap _ q, Λ.lim_comap _ r, Λ.lim_comap _ s] at this
  exact fun a b c => this ⟨a, b, c⟩

variable {Λ} {a b c d : ∀ i, AddMonoid.End (L i).M} {a' b' c' d' : AddMonoid.End K.M}

theorem exists_graph {G} (p : P G) (h : ∀ i, IsGraph (a i) (G i)) : ∃ b, IsGraph b (Λ.lim G) := by
  have total (u : K.M) : ∃ x ∈ Λ.lim G, x (.inl ()) = u := by
    have := Λ.lim_mono P.top (P.map (f := .fst) p)
      (.of_forall fun i x _ => mem_map.2 ⟨Sum.elim x fun _ => a i (x ()), by simp [h i _], by simp⟩)
    rw [Λ.lim_top, Λ.lim_map _ p] at this
    simpa [funext_iff, Unique.forall_iff] using this (mem_top (x := fun _ => u))
  have uniq {x y} (m : x ∈ Λ.lim G) (m' : y ∈ Λ.lim G) (e : x (.inl ()) = y (.inl ())) : x (.inr ()) = y (.inr ()) := by
    simpa [funext_iff, sub_eq_zero, e] using transfer Λ p 1 p 1 P.bot (.pull fun _ : Unit => .inl ()) P.bot
      (.pull fun _ : Unit => .inr ()) (.of_forall fun i x => by simp [h i _, funext_iff]; grind) (x - y)
      (by simpa using sub_mem m m') (by simpa using sub_mem m m')
  choose f m e using total
  refine ⟨AddMonoidHom.mk' (fun u => f u (.inr ())) fun u w => uniq (m _) (add_mem (m u) (m w)) (by simp [e]),
    fun x => ⟨fun h => uniq (m _) h (e _), fun h => ?_⟩⟩
  convert m (x (.inl ())) using 1; ext (_ | _); exacts [(e _).symm, h.symm]

theorem HasOperatorLimit.one : HasOperatorLimit Λ (fun _ => 1) 1 := by
  have h (L : Lin) : IsGraph (L := L) 1 (ker (.fst - .snd)) := by simp [IsGraph, funext_iff, sub_eq_zero, Unique.forall_iff]
  exact ⟨_, P.comap P.bot, fun _ => h _, by rw [Λ.lim_comap _ P.bot, Λ.lim_bot]; exact h _⟩

theorem HasOperatorLimit.square (ha : HasOperatorLimit Λ a a') (hb : HasOperatorLimit Λ b b') (hc : HasOperatorLimit Λ c c') (hd : HasOperatorLimit Λ d d')
    (h : ∀ᶠ i in 𝒰, a i * b i = c i * d i) : a' * b' = c' * d' := by
  obtain ⟨_, p, e, e'⟩ := ha; obtain ⟨_, q, f, f'⟩ := hb; obtain ⟨_, r, g, g'⟩ := hc; obtain ⟨_, s, k, k'⟩ := hd
  refine DFunLike.ext _ _ fun x => ?_
  simpa [e' _, f' _, g' _, k' _] using transfer Λ q (two 0 1) s (two 0 2) r (two 2 3) p (two 1 3)
    (h.mono fun i h x => by
      have : a i (b i (x 0)) = c i (d i (x 0)) := DFunLike.congr_fun h (x 0)
      simp [e i _, f i _, g i _, k i _]; grind) ![x, b' x, d' x, c' (d' x)]

theorem HasOperatorLimit.mul (ha : HasOperatorLimit Λ a a') (hb : HasOperatorLimit Λ b b') (hc : HasOperatorLimit Λ c c') (h : ∀ᶠ i in 𝒰, a i = b i * c i) : a' = b' * c' :=
  ha.square .one hb hc h

theorem HasOperatorLimit.eq_one (ha : HasOperatorLimit Λ a a') (h : ∀ᶠ i in 𝒰, a i = 1) : a' = 1 := ha.mul .one .one h

theorem HasOperatorLimit.add (ha : HasOperatorLimit Λ a a') (hb : HasOperatorLimit Λ b b') (hc : HasOperatorLimit Λ c c') (h : ∀ᶠ i in 𝒰, a i = b i + c i) : a' = b' + c' := by
  obtain ⟨_, p, e, e'⟩ := ha; obtain ⟨_, q, f, f'⟩ := hb; obtain ⟨_, r, g, g'⟩ := hc
  refine DFunLike.ext _ _ fun x => show _ = b' x + c' x from ?_
  simpa [e' _, f' _, g' _] using transfer Λ q (two 0 1) q (two 0 1) r (two 0 2) p
    (.pair (.pull fun _ => 0) (.of fun x _ => x 1 + x 2) : Mat (Fin 3) (Unit ⊕ Unit))
    (h.mono fun i h x => by
      have : a i (x 0) = b i (x 0) + c i (x 0) := DFunLike.congr_fun h (x 0)
      simp [e i _, f i _, g i _]; grind) ![x, b' x, c' x]

theorem HasOperatorLimit.maps (ha : HasOperatorLimit Λ a a') {X Y : ∀ i, (L i).Sub Unit} (q : P X) (r : P Y)
    (h : ∀ᶠ i in 𝒰, ∀ x ∈ X i, (fun k => a i (x k)) ∈ Y i) : ∀ x ∈ Λ.lim X, (fun k => a' (x k)) ∈ Λ.lim Y := fun x => by
  obtain ⟨_, p, e, e'⟩ := ha
  simpa [e' _] using transfer Λ p 1 p 1 q .fst r .snd (h.mono fun i h x m _ m' => by
    rw [Mat.one_app, e i] at m; convert h _ m' using 1; ext; simp [m]) (Sum.elim x fun k => a' (x k))

theorem HasOperatorLimit.isClosed (ha : HasOperatorLimit Λ a a') : IsClosed {p : K.Sub Unit × K.Sub Unit | ∀ x ∈ p.1, (fun k => a' (x k)) ∈ p.2} := by
  obtain ⟨G, -, -, e⟩ := ha
  convert isClosed_le (f := fun p : K.Sub Unit × K.Sub Unit => Λ.lim G ⊓ p.1.comap .fst) (g := fun p => p.2.comap .snd)
    (by fun_prop) (by fun_prop) with p
  refine ⟨fun h x m => ?_, fun h x m => by simpa using @h (Sum.elim x fun k => a' (x k)) (by simpa [e _] using m)⟩
  rw [mem_inf, e] at m; rw [Lin.Sub.mem_comap]; convert h _ m.2 using 1; ext; simp [m.1]

end GaussianFoundations.Cube.InfiniteSiteLimit
