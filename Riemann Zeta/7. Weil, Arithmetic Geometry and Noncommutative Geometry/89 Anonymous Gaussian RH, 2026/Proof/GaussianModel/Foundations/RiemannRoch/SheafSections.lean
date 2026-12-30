-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.ResolvedRiemannRoch
import GaussianModel.Foundations.Sheaves.Slopes.Bundles

noncomputable section
namespace GaussianFoundations.RiemannRochFamily.Tower
open Lin.Sub Filter Topology Sheaf
variable {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {w w' : ℝ} {j k m : ℕ} (Ω : Tower)

/-- Predicate for sheaf sections used in `RiemannRochFamily.Tower.Lifts.mono`, `RiemannRochFamily.Tower.lifts_of_le`. -/
def Lifts (Y : Ω.L'.Sub κ) (f : Mat κ ι) (U : Ω.L'.Sub (Fin k × ι)) : Prop :=
  ∀ᶠ m in atTop, ∀ h : k ≤ m, U.map ((Mat.widen h).left ι) ≤ (Ω.Γ m Y).map (f.right (Fin m))

/-- Construction for sheaf sections used in `RiemannRochFamily.Tower.rising_pieces`, `RiemannRochFamily.Tower.sections`. -/
def pieces (k : ℕ) [Core Ω.L'] (F : Ω.L'.Sheaf ι) : Set (Ω.L'.Sub (Fin k × ι)) :=
  {U | Ω.Λ.Strict U ∧ ∃ (κ : Type) (_ : Finite κ) (Y : Ω.L'.Sub κ) (f : Mat κ ι), Ω.Resolved Y ∧ Bdl Y ∧ (sheaf Y).map f ≤ F ∧ Ω.Lifts Y f U}

/-- `lub (Ω.pieces k F)`, as used in `RiemannRochFamily.Tower.le_sections`, `RiemannRochFamily.Tower.rk_sections`. -/
def sections (k : ℕ) [Core Ω.L'] (F : Ω.L'.Sheaf ι) : Ω.L'.Sub (Fin k × ι) := lub (Ω.pieces k F)

variable {Ω} {Y : Ω.L'.Sub κ} {f : Mat κ ι} {U : Ω.L'.Sub (Fin k × ι)} {g : Equiv.Perm Site}

theorem map_right_right {L : Lin} (V : L.Sub (Fin k × κ)) (f : Mat κ μ) (f' : Mat μ ι) :
    (V.map (f.right (Fin k))).map (f'.right (Fin k)) = V.map ((f'.comp f).right (Fin k)) := by rw [Lin.Sub.map_map]; congr 1; ext; simp

theorem map_widen_right {L : Lin} (V : L.Sub (Fin k × κ)) (f : Mat κ ι) (h : k ≤ m) :
    (V.map (f.right (Fin k))).map ((Mat.widen h).left ι) = (V.map ((Mat.widen h).left κ)).map (f.right (Fin m)) := by
  rw [Lin.Sub.map_map, Lin.Sub.map_map, ← Mat.tens_eq, Mat.tens]

theorem map_widen_widen {L : Lin} (V : L.Sub (Fin j × ι)) (h : j ≤ k) (h' : k ≤ m) :
    (V.map ((Mat.widen h).left ι)).map ((Mat.widen h').left ι) = V.map ((Mat.widen (h.trans h')).left ι) := by
  rw [Lin.Sub.map_map, ← Mat.widen_comp h h']; congr 1; ext; simp only [Mat.comp_app, Mat.left_app]

theorem lifts_of_le (o : On Ω.Sᶜ Y) (h : k ≤ m) (l : U.map ((Mat.widen h).left ι) ≤ (Ω.Γ m Y).map (f.right (Fin m))) : Ω.Lifts Y f U :=
  (eventually_ge_atTop m).mono fun n h' _ => by grw [← map_widen_widen U h h', l, map_widen_right, map_le_iff.2 (sec_widen o h').ge]

theorem Lifts.mono (h : Ω.Lifts Y f U) {Z : Ω.L'.Sub μ} {f'} (e : Mat κ μ) (o : On Ω.Sᶜ Y) (o' : On Ω.Sᶜ Z) (l : Y.map e ≤ Z) (c : Mat.comp f' e = f) :
    Ω.Lifts Z f' U := Eventually.mono h fun m h l' => by grw [h l', Γ, Γ, ← map_sec_le e o o' l, map_right_right, c]

theorem Γ_inf_Δ (o : On Ω.Sᶜ Y) (l : w ≤ m) : Ω.Γ m Y ⊓ Ω.Δ m w (Y ⊓ Lin.Sub.ker f) = Ω.Γ m Y ⊓ ((Ω.T m w).left ι).comap (f.right (Fin m)) := by
  rw [Δ, sec_inf o (by in_class), sec_comap f (by simp), ← Δ_bot l, ← inf_assoc, inf_of_le_left (Γ_le o)]

theorem rk_map_inf (o : On Ω.Sᶜ Y) (l : w ≤ m) :
    rk ((Ω.Γ m Y).map (f.right (Fin m)) ⊓ (Ω.T m w).left ι) = Ω.g m (Y ⊓ Lin.Sub.ker f) Y w - rk (Ω.Γ m (Y ⊓ Lin.Sub.ker f)) := by
  have e : Ω.Γ m (Y ⊓ Lin.Sub.ker f) = Ω.Γ m Y ⊓ Lin.Sub.ker (f.right (Fin m)) := by rw [Γ, sec_inf o (by in_class), sec_comap f (by simp)]; simp
  rw [Tower.g, Γ_inf_Δ o l, ← rk_exact (f.right (Fin m)) (Ω.Γ m Y ⊓ _), map_inf_comap, inf_assoc,
    inf_of_le_right (Lin.Sub.comap_mono (f.right (Fin m)) bot_le), e]; ring

theorem rk_comap_inf (V : Ω.L'.Sub (Fin m × ι)) (h : k ≤ m) (l : w ≤ k) :
    rk (V.comap ((Mat.widen h).left ι) ⊓ (Ω.T k w).left ι) = rk (V ⊓ (Ω.T m w).left ι) := by
  rw [← rk_map_widen h, inf_comm, map_inf_comap, ← left_map, Ω.map_T h l, inf_comm]

variable [Sheaves Ω.L'] {F G : Ω.L'.Sheaf ι}

theorem rising_pieces (k) (F : Ω.L'.Sheaf ι) : Rising (Ω.pieces k F) := by
  refine ⟨⟨⊥, by simp, ι, ‹_›, ⊥, 1, by simp [Lifts]⟩, ?_⟩
  rintro U ⟨s, _, _, Y, f, r, b, l, h⟩ V ⟨s', _, _, Y', f', r', b', l', h'⟩
  have p := Class.prod _ r r'
  refine ⟨U ⊔ V, ⟨by in_class, _, inferInstance, Y.prod Y', f.copair f', p, by in_class, ?_, ?_⟩, by simp⟩
  · rw [sheaf_prod b b', map_copair_prod]; exact sup_le l l'
  filter_upwards [h.mono (f' := f.copair f') .inl r.1 p.1 (by simp [map_inl]) (by ext; simp),
    h'.mono (f' := f.copair f') .inr r'.1 p.1 (by simp [map_inr]) (by ext; simp)] with m a b h
  rw [Lin.Sub.map_sup]; exact sup_le (a h) (b h)

theorem strict_sections : Ω.Λ.Strict (Ω.sections k F) := (rising_pieces k F).induction (Ω.Λ.closed_strict _) fun _ => And.left

theorem le_sections (s : Ω.Λ.Strict U) (r : Ω.Resolved Y) (b : Bdl Y) (l : (sheaf Y).map f ≤ F) (h : Ω.Lifts Y f U) : U ≤ Ω.sections k F :=
  (rising_pieces k F).le ⟨s, _, ‹_›, Y, f, r, b, l, h⟩

theorem map_sections_le (e : Mat ι μ) {G} (l : F.map e ≤ G) : (Ω.sections k F).map (e.right (Fin k)) ≤ Ω.sections k G := by
  refine map_le_iff.2 ((rising_pieces k F).lub_le ?_)
  rintro U ⟨s, _, _, Y, f, r, b, l', h⟩
  exact map_le_iff.1 (le_sections (f := e.comp f) (by in_class) r b (by grw [← Lin.Sub.map_map, l', l])
    (Eventually.mono h fun m h l => by grw [map_widen_right, h l, map_right_right]))

theorem sections_mono (l : F ≤ G) : Ω.sections k F ≤ Ω.sections k G :=
  (rising_pieces k F).lub_le fun _ ⟨s, _, _, _, _, r, b, l', h⟩ => le_sections s r b (l'.trans l) h

theorem Γ_le_sections (r : Ω.Resolved Y) (b : Bdl Y) : Ω.Γ k Y ≤ Ω.sections k (sheaf Y) :=
  le_sections (f := 1) (strict_sec r.1) r b (by simp) (lifts_of_le r.1 le_rfl (by apply le_of_eq; congr 1; ext; simp))

theorem sections_le_Γ (o : On Ω.Sᶜ (sat F)) : Ω.sections k F ≤ Ω.Γ k (sat F) := (rising_pieces k F).lub_le <| by
  rintro U ⟨s, _, _, Y, f, r, b, l, h⟩
  obtain ⟨m, h, l'⟩ := (h.and (eventually_ge_atTop k)).exists
  rw [Γ, ← sec_widen o l', ← map_le_iff]
  exact (h l').trans (map_sec_le f r.1 o (by simpa [b] using sat.mono l))

theorem inf_comap_le (e : Mat ι μ) (G : Ω.L'.Sheaf μ) :
    Ω.sections k F ⊓ (Ω.sections k G).comap (e.right (Fin k)) ≤ Ω.sections k (F ⊓ G.comap e) := by
  refine (rising_pieces k F).induction (p := fun U => U ⊓ _ ≤ _) (isClosed_le (by fun_prop) continuous_const) ?_
  rintro U ⟨s, _, _, Y, f, r, b, l, h⟩
  refine (rising_pieces k G).induction (p := fun V => U ⊓ V.comap _ ≤ _) (isClosed_le (by fun_prop) continuous_const) ?_
  rintro V ⟨s', _, _, Y', f', r', b', l', h'⟩
  have o := r.1
  have o' := r'.1
  refine le_sections (Y := Y.prod Y' ⊓ Lin.Sub.ker (f'.comp .snd - (e.comp f).comp .fst)) (f := f.comp .fst) (by in_class) (by in_class) (by in_class) ?_ ?_
  · rw [sheaf_inf (by in_class) (by in_class), sheaf_prod b b', sheaf_ker, map_le_iff]
    intro x; simp only [mem_inf, mem_prod, Lin.Sub.mem_comap, Lin.Sub.mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
    exact fun m => ⟨l ⟨_, m.1.1, rfl⟩, l' ⟨_, m.1.2, m.2⟩⟩
  filter_upwards [h, h'] with m h h' le x hx
  obtain ⟨y, hy, rfl⟩ := h le (Lin.Sub.map_mono _ inf_le_left hx)
  have : ((U ⊓ V.comap (e.right (Fin k))).map ((Mat.widen le).left ι)).map (e.right (Fin m)) ≤ (Ω.Γ m Y').map (f'.right (Fin m)) := by
    grw [← map_widen_right, map_inf_comap, inf_le_right, h' le]
  obtain ⟨y', hy', eq⟩ := this ⟨_, hx, rfl⟩
  rw [Γ, sec_inf (by in_class) (by in_class), Lin.Sub.prod, sec_inf (by in_class) (by in_class), sec_comap _ o, sec_comap _ o', sec_comap _ (by simp)]
  refine Lin.Sub.mem_map.2 ⟨fun p => p.2.elim (fun i => y (p.1, i)) fun i => y' (p.1, i), ?_, by simp⟩
  simp only [mem_inf, Lin.Sub.mem_comap, Γ_bot]
  exact ⟨⟨by simpa using hy, by simpa using hy'⟩, by simpa [funext_iff, sub_eq_zero] using eq⟩

theorem sections_top : Ω.sections k (⊤ : Ω.L'.Sheaf ι) = ⊤ := by simpa using Γ_le_sections (k := k) (Y := (⊤ : Ω.L'.Sub ι)) (by simp) (by simp)

theorem sections_inf : Ω.sections k (F ⊓ G) = Ω.sections k F ⊓ Ω.sections k G :=
  le_antisymm (le_inf (sections_mono inf_le_left) (sections_mono inf_le_right)) fun x m => by
    simpa using inf_comap_le (k := k) (F := F) 1 G (show x ∈ _ by simpa using m)

theorem sections_comap (f : Mat κ ι) : Ω.sections k (F.comap f) = (Ω.sections k F).comap (f.right (Fin k)) :=
  le_antisymm (map_le_iff.1 (map_sections_le f (map_le_iff.2 le_rfl))) (by simpa [sections_top] using inf_comap_le (k := k) (F := ⊤) f F)

theorem sections_widen (le : j ≤ k) : (Ω.sections k F).comap ((Mat.widen le).left ι) = Ω.sections j F := by
  refine le_antisymm ((rising_pieces k F).induction (p := fun U => U.comap _ ≤ _) (isClosed_le (by fun_prop) continuous_const) ?_)
    ((rising_pieces j F).lub_le ?_) <;> rintro U ⟨s, _, _, Y, f, r, b, l, h⟩
  · refine le_sections (by in_class) r b l ?_
    filter_upwards [h, eventually_ge_atTop k] with m h l _
    grw [← map_widen_widen _ le l, map_comap_eq, inf_le_right, h l]
  · exact map_le_iff.1 (le_sections (by in_class) r b l (Eventually.mono h fun m h l => (map_widen_widen ..).le.trans (h _)))

theorem perm_sections_le (e : ∀ s ∈ Ω.S, g s = s) (F : Ω.L'.Sheaf ι) : perm g (Ω.sections k F) ≤ Ω.sections k (move g F) := by
  refine (rising_pieces k F).induction (p := fun U => perm g U ≤ _) (isClosed_le (by fun_prop) continuous_const) ?_
  rintro U ⟨s, _, _, Y, f, r, b, l, h⟩
  refine le_sections (f := f) (Ω.Λ.strict_perm g s) (resolved_perm e r) (by simpa) (by simpa using (move g).mono l) (Eventually.mono h fun m h l => ?_)
  grw [Γ, ← perm_sec_le r.1 e, ← Hom.map_map, ← Hom.map_map]; exact Lax.mono _ (h l)

theorem sections_move (e : ∀ s ∈ Ω.S, g s = s) : Ω.sections k (move g F) = perm g (Ω.sections k F) := by
  refine le_antisymm ((perm g⁻¹).le_iff.1 ?_) (perm_sections_le e F)
  simpa using perm_sections_le (k := k) (g := g⁻¹) (fun s m => Equiv.Perm.inv_eq_iff_eq.2 (e s m).symm) (move g F)

theorem rk_sections (d : images Ω.Resolved F) (le : w ≤ k) : rk (Ω.sections k F ⊓ (Ω.T k w).left ι) = H0 ⊥ F w := by
  refine le_antisymm ((rising_pieces k F).induction (p := fun U => rk (U ⊓ _) ≤ _) (isClosed_le (by fun_prop) continuous_const) ?_) ?_
  · rintro U ⟨s, _, _, Y, f, r, b, l, h⟩
    obtain ⟨m, h, l'⟩ := (h.and (eventually_ge_atTop k)).exists
    have le' := le.trans (Nat.cast_le.2 l')
    grw [map_le_iff.1 (h l'), rk_comap_inf _ l' le, rk_map_inf r.1 le', ← H0_sub_le bot_le l, H0_map_sheaf f b]
    linarith [g_le (B := Y ⊓ Lin.Sub.ker f) ⟨by in_class, b, inf_le_left⟩ (by in_class) r.1 le']
  obtain ⟨_, _, Y, f, r, b, rfl⟩ := d
  rw [H0_map_sheaf f b]
  refine le_of_tendsto (tendsto_g ⟨by in_class, b, inf_le_left⟩ (by in_class) r w) ((eventually_ge_atTop k).mono fun m l => ?_)
  rw [← rk_map_inf r.1 (le.trans (Nat.cast_le.2 l)), ← rk_comap_inf _ l le]
  exact rk_mono (inf_le_inf_right _ (le_sections (Class.comap _ (Class.map _ (strict_sec r.1))) r b le_rfl (lifts_of_le r.1 l (map_le_iff.2 le_rfl))))

theorem sections_strict (s : Ω.Λ.Strict Y) (o : On Ω.Sᶜ Y) : Ω.sections k (sheaf Y) = Y.right (Fin k) := by
  have r := resolved_strict s o
  have c := Ω.Λ.strict_le s
  refine (eq_of_le_of_rk_le ((right_le_Γ s o).trans (Γ_le_sections r c.1)) (le_of_eq ?_)).symm
  simpa [H0_bot_sheaf c.1, h0_neutral Neutral.bot c bot_le] using rk_sections (k := k) (images_sheaf r) le_rfl

theorem generation (f : Mat ι κ) (d : images Ω.Resolved F) (l : w ≤ w') (l' : w' ≤ k) :
    (w' - w) * rk ((sat F).map f) - H1 ⊥ F w ≤ exc ((Ω.sections k F ⊓ (Ω.T k w').left ι).map (f.right (Fin k))) ((Ω.T k w).left κ) := by
  have o := (sat_of_images d).1
  have m : (Ω.T k w).left ι ≤ (Ω.T k w').left ι := left_mono (Ω.T_mono k l)
  have e := Γ_inf_Δ (f := f) o (l.trans l')
  have s := sections_le_Γ (k := k) o
  have a := (excess_mono₃ (a := Ω.sections k F ⊓ (Ω.T k w').left ι ⊓ ((Ω.T k w).left κ).comap (f.right (Fin k))) (by order) le_rfl).trans
    (exc_delta_inf_T_le_mul_rk (B := sat F ⊓ Lin.Sub.ker f) (by in_class) l l')
  have b := rk_sections d (l.trans l')
  rw [excess_eq_rank_sub_rank_inf₂, sub_le_comm] at a
  replace a := (a.trans (rk_mono (by order))).trans b.le
  rw [← excess_comap_eq, excess_eq_rank_sub_rank_inf₂, rk_sections d l']
  have c := H0_sub_H1 ⊥ F w
  have c' := H0_sub_H1 ⊥ F w'
  simp only [Lax.map_bot, rk_bot, ← rk_exact f (sat F)] at c c'
  linarith [H1_nonneg (bot_le (a := F)) w']

/-- Construction for sheaf sections in terms of `RiemannRochFamily.Tower`, `Sheaves`. -/
def toSections {I : Type*} {A : I → Ω.L'.Sub Unit} (h : ∀ i, ∃ g, Ω.Resolved (perm g (A i))) : Sections Ω.Λ.constants A :=
  have d : Ω.Λ.constants.sheavesOff A Ω.S ≤ images Ω.Resolved := (Constants.sheavesOff_eq Ω.countable).le.trans <| images_mono fun _ _ _ m =>
    regular_off Ω.countable _ closed_resolved hasSteps_resolved (fun _ _ => resolved_perm) (fun _ => resolved_strict)
      (fun i => (h i).imp fun _ r => ⟨r.1, r⟩) m.1 m.2
  { sites := Ω.S
    countable := Ω.countable
    T := Ω.T
    Γ k F := Ω.sections k F
    const_T := Ω.strict_T
    on_T := Ω.on_T
    T_mono := Ω.T_mono
    rk_T := Ω.rk_T
    map_T h _ := Ω.map_T h
    const_Γ _ _ := strict_sections
    Γ_move _ _ _ := sections_move
    Γ_inf _ _ _ _ _ := sections_inf
    Γ_comap _ f _ _ := sections_comap f
    Γ_const _ _ := sections_strict
    comap_widen h _ := sections_widen h
    rk_inf_T m _ := rk_sections (d m)
    generation f _ _ _ _ m _ := generation f (d m) }

end GaussianFoundations.RiemannRochFamily.Tower
