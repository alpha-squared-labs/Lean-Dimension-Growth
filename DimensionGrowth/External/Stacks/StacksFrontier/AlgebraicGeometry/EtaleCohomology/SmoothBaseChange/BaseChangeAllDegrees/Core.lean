/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.CitedStatements
public import StacksFrontier.CategoryTheory.Sites.Modules.TorsionSheavesAsZModModules

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace Stacks.EtaleCohomology.SmoothBaseChange

attribute [local instance] HasDerivedCategory.standard

/-- `BC(f, n, q)` of Stacks, Remark 0F02, for every degree `q`. -/
def BaseChangeAllDegrees {X S : Scheme.{u}} (f : X ⟶ S) (n : ℤ) : Prop :=
  ∀ q₀ : ℤ, BaseChangeHolds f n q₀

/-- `BC(f, n, q)` in every degree, in the form it is used: the base change map of every diagram
of two cartesian squares over `f` is an isomorphism in every degree at every sheaf annihilated by
`n`. -/
theorem BaseChangeAllDegrees.isIso {X S : Scheme.{u}} {f : X ⟶ S} {n : ℤ}
    (H : BaseChangeAllDegrees f n) {S' X' T Y : Scheme.{u}} (s : S' ⟶ S) (p : X' ⟶ X)
    (f' : X' ⟶ S') (hp : IsPullback p f' f s) (g : T ⟶ S') (h : Y ⟶ X') (e : Y ⟶ T)
    (sq : IsPullback h e f' g) [QuasiCompact g] [QuasiSeparated g]
    (F : Sheaf (smallEtaleTopology T) Ab.{u + 1})
    (hF : ∀ (U : T.Etale) (x : F.obj.obj (Opposite.op U)), n • x = 0) (q : ℕ) :
    IsIso ((higherBaseChangeMapAb f' g h e sq.w q).app F) :=
  H q s p f' hp g h e sq F hF q le_rfl

/-- `BC(f, n, q)` in every degree follows from the statement in every degree `q : ℕ`. -/
theorem BaseChangeAllDegrees.of_isIso {X S : Scheme.{u}} {f : X ⟶ S} {n : ℤ}
    (H : ∀ {S' X' T Y : Scheme.{u}} (s : S' ⟶ S) (p : X' ⟶ X)
      (f' : X' ⟶ S') (_hp : IsPullback p f' f s) (g : T ⟶ S') (h : Y ⟶ X') (e : Y ⟶ T)
      (sq : IsPullback h e f' g) [QuasiCompact g] [QuasiSeparated g]
      (F : Sheaf (smallEtaleTopology T) Ab.{u + 1}),
      (∀ (U : T.Etale) (x : F.obj.obj (Opposite.op U)), n • x = 0) → ∀ q : ℕ,
      IsIso ((higherBaseChangeMapAb f' g h e sq.w q).app F)) :
    BaseChangeAllDegrees f n :=
  fun _ _ _ _ _ s p f' hp g h e sq _ _ F hF q _ => H s p f' hp g h e sq F hF q

/-- Invertibility of the base change map on higher direct images depends on the morphisms of the
square only through their values. -/
theorem isIso_higherBaseChangeMapAb_congr {X' Y S T : Scheme.{u}} {f₁ f₂ : X' ⟶ S}
    {g₁ g₂ : T ⟶ S} {h₁ h₂ : Y ⟶ X'} {e₁ e₂ : Y ⟶ T} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (hh : h₁ = h₂) (he : e₁ = e₂) (w₁ : h₁ ≫ f₁ = e₁ ≫ g₁) (w₂ : h₂ ≫ f₂ = e₂ ≫ g₂) (q : ℕ)
    (F : Sheaf (smallEtaleTopology T) Ab.{u + 1}) :
    IsIso ((higherBaseChangeMapAb f₁ g₁ h₁ e₁ w₁ q).app F) ↔
      IsIso ((higherBaseChangeMapAb f₂ g₂ h₂ e₂ w₂ q).app F) := by
  subst hf hg hh he
  rfl

/-- Inverse image of abelian sheaves on the small étale sites preserves annihilation by `n`. -/
theorem zsmul_pullbackAb_eq_zero {T T' : Scheme.{u}} (e : T' ⟶ T)
    (F : Sheaf (smallEtaleTopology T) Ab.{u + 1}) (n : ℤ)
    (hF : ∀ (U : T.Etale) (x : F.obj.obj (Opposite.op U)), n • x = 0) (U : T'.Etale)
    (x : ((smallEtalePullbackAb e).obj F).obj.obj (Opposite.op U)) : n • x = 0 := by
  have h0 : n • 𝟙 F = 0 :=
    (Stacks.Cohomology.ZModSheaf.zsmul_id_eq_zero_iff F n).2 fun U x => hF U.unop x
  have h1 : n • 𝟙 ((smallEtalePullbackAb e).obj F) = 0 := by
    have h := congrArg (smallEtalePullbackAb e).map h0
    rwa [Functor.map_zsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
  exact (Stacks.Cohomology.ZModSheaf.zsmul_id_eq_zero_iff _ n).1 h1 (Opposite.op U) x

/-! ### Isomorphism of the source -/

/-- `BC(f, n, q)` in every degree depends on `f` only up to an isomorphism of its source. -/
theorem BaseChangeAllDegrees.of_iso {X₀ X S : Scheme.{u}} (i : X₀ ≅ X) {f : X ⟶ S} {n : ℤ}
    (H : BaseChangeAllDegrees f n) : BaseChangeAllDegrees (i.hom ≫ f) n := by
  refine BaseChangeAllDegrees.of_isIso fun s p f' hp g h e sq _ _ F hF q => ?_
  have hi : IsPullback i.hom (i.hom ≫ f) f (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have hp' : IsPullback (p ≫ i.hom) f' f s := by
    simpa using hp.paste_horiz hi
  exact H.isIso s (p ≫ i.hom) f' hp' g h e sq F hF q

/-! ### Composition -/

/-- **`BC(f, n, q)` in every degree is stable under composition** (Stacks 0EZS). If `f₁ : X ⟶ S`
and `f₂ : W ⟶ X` satisfy it, so does `f₂ ≫ f₁`. A diagram over `f₂ ≫ f₁` is split along the base
change `X' = X ×_S S'` into a diagram over `f₁` and a diagram over `f₂`, and the base change map
of the outer rectangle is invertible because the two maps it is pasted from are. -/
theorem BaseChangeAllDegrees.comp (h0EZS : HigherBaseChangePaste.{u}) {W X S : Scheme.{u}}
    {f₂ : W ⟶ X} {f₁ : X ⟶ S} {n : ℤ} (H₂ : BaseChangeAllDegrees f₂ n)
    (H₁ : BaseChangeAllDegrees f₁ n) : BaseChangeAllDegrees (f₂ ≫ f₁) n := by
  refine BaseChangeAllDegrees.of_isIso fun {S' W' T Y} s p f' hp g h e sq _ _ F hF q => ?_
  have hp₁ : IsPullback (pullback.fst f₁ s) (pullback.snd f₁ s) f₁ s :=
    IsPullback.of_hasPullback f₁ s
  let f₂' : W' ⟶ pullback f₁ s := pullback.lift (p ≫ f₂) f' (by
    rw [Category.assoc, hp.w])
  have hf₂'₂ : f₂' ≫ pullback.snd f₁ s = f' := pullback.lift_snd _ _ _
  have hp₂ : IsPullback p f₂' f₂ (pullback.fst f₁ s) :=
    IsPullback.of_bot (by rwa [hf₂'₂]) (pullback.lift_fst _ _ _).symm hp₁
  have sq₁ : IsPullback (pullback.fst (pullback.snd f₁ s) g)
      (pullback.snd (pullback.snd f₁ s) g) (pullback.snd f₁ s) g :=
    IsPullback.of_hasPullback _ _
  let k : Y ⟶ pullback (pullback.snd f₁ s) g := pullback.lift (h ≫ f₂') e (by
    rw [Category.assoc, hf₂'₂, sq.w])
  have hk₂ : k ≫ pullback.snd (pullback.snd f₁ s) g = e := pullback.lift_snd _ _ _
  have sq₂ : IsPullback h k f₂' (pullback.fst (pullback.snd f₁ s) g) :=
    IsPullback.of_bot (by rwa [hk₂, hf₂'₂]) (pullback.lift_fst _ _ _).symm sq₁
  have i₁ := H₁.isIso s (pullback.fst f₁ s) (pullback.snd f₁ s) hp₁ g _ _ sq₁ F hF q
  have i₂ := H₂.isIso (pullback.fst f₁ s) p f₂' hp₂ (pullback.fst (pullback.snd f₁ s) g) h k
    sq₂ ((smallEtalePullbackAb (pullback.snd (pullback.snd f₁ s) g)).obj F)
    (zsmul_pullbackAb_eq_zero _ F n hF) q
  exact (isIso_higherBaseChangeMapAb_congr hf₂'₂ rfl rfl hk₂ _ _ q F).1
    (h0EZS g (pullback.fst (pullback.snd f₁ s) g) h (pullback.snd f₁ s) f₂'
      (pullback.snd (pullback.snd f₁ s) g) k sq₁.w sq₂.w q F i₁ i₂)

end Stacks.EtaleCohomology.SmoothBaseChange

end
