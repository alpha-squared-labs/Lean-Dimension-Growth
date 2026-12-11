module

public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.JacobianPointGroup
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.DegreeZeroDivisibility
public import StacksFrontier.AlgebraicGeometry.Picard.FrobeniusTorsion
public import StacksFrontier.AlgebraicGeometry.Variety.Frobenius.Iterated
import StacksCore.Tactic.EgaSgaAttribute

/-!
# The Frobenius endomorphism of the Jacobian of a curve with a twisted Frobenius

Let `X` be a smooth projective curve over a field `k` of characteristic `p`, and `Ψ : X ⟶ X` a
morphism of schemes lying over the `n`-fold Frobenius of `Spec k` (`Ψ ≫ f = f ≫ F^n`). For every
`k`-scheme `T` the morphisms `Ψ` and `F_T^n` (the `n`-fold absolute Frobenius of `T`) induce a
morphism `Θ_T = Ψ × F_T^n : X_T ⟶ X_T` of the base changes, natural in `T`. Pulling back along
`Θ_T` is an endomorphism of the presheaf `T ↦ Pic(X_T)`, hence of the Picard functor
`Pic_{X/k}`, its fppf sheafification.

This file constructs the induced endomorphism `F` of the Jacobian `J = Pic^0_{X/k}`: by Yoneda
the endomorphism of `Pic_{X/k}` is an endomorphism of the Picard scheme, which carries the
connected component `Pic^0_{X/k}` of the identity into itself because `Pic^0_{X/k}` is open and
closed; and since it respects the group laws of the values of the Picard functor, `F` is a
homomorphism of group objects.

On rational points `F` is `Ψ^*` on `Pic^0(X)`. Its derivative at the identity vanishes: a
tangent vector is a point of `Pic^0_{X/k}` over the dual numbers `κ[ε]`, and since the Frobenius
of `κ[ε]` factors through the closed point (`(a + bε)^{p^n} = a^{p^n}`), `Θ^*` of it is
pulled back from the closed point, where the tangent vector restricts to the identity.

## Main definitions

* `Stacks.PicardFunctor.twistedBaseChangeMap`: `Θ_T : X_T ⟶ X_T`.
* `Stacks.PicardFunctor.twistedPicardPresheafMap`, `Stacks.PicardFunctor.twistedPicardMap`:
  `Θ^*` on the presheaf `T ↦ Pic(X_T)` and on the Picard functor.
* `Stacks.PicardFunctor.twistedPicardSchemeHom`: the induced endomorphism of the Picard scheme.
* `Stacks.PicardFunctor.twistedJacobianHom`, `Stacks.PicardFunctor.jacobianFrobenius`: the
  endomorphism `F` of `Pic^0_{X/k}`, in the site and as a scheme over `k`.

## Main results

* `Stacks.PicardFunctor.isMonHom_jacobianFrobenius`: `F` is a homomorphism.
* `Stacks.PicardFunctor.jacobianPointsAddEquiv_comp_jacobianFrobenius`: on `J(k) = Pic^0(X)`,
  `F` is `Ψ^*`.
* `Stacks.PicardFunctor.tangent_comp_jacobianFrobenius`: `F` kills tangent vectors at the
  identity.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.Frobenius
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace Stacks.PicardFunctor

/-- In characteristic `p`, a `p ^ n`-th power (`n ≥ 1`) of a dual number is the constant
dual number of the `p ^ n`-th power of its constant part. -/
@[sga "3 VIIA 4.1.2" "special case"]
theorem _root_.TrivSqZeroExt.pow_charP_eq_inl {K : Type*} [Field K] (p : ℕ) [Fact p.Prime]
    [CharP K p] (n : ℕ) (hn : 0 < n) (x : DualNumber K) :
    x ^ p ^ n = TrivSqZeroExt.inl (x.fst ^ p ^ n) := by
  ext
  · simp
  · rw [TrivSqZeroExt.snd_pow, TrivSqZeroExt.snd_inl]
    have h0 : ((p ^ n : ℕ) : K) = 0 := by
      rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow hn.ne']
    rw [nsmul_eq_mul, h0, zero_mul]

section Presheaf

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk) (p : ℕ) [Fact p.Prime]
  (hS : IsInCharacteristic (Spec (.of k)) p) (n : ℕ) (Ψ : X ⟶ X)
  (hΨ : Ψ ≫ B.inclusion.map f = B.inclusion.map f ≫ absoluteFrobeniusPow (Spec (.of k)) p hS n)

omit [Fact (Nat.Prime p)] in
include hS in
/-- The characteristic of a test scheme over `k`. -/
theorem isInCharacteristic_testScheme (T : BigFppfOver B (Spec (.of k)) hk) :
    IsInCharacteristic ((BigFppfOver.toScheme B (Spec (.of k)) hk).obj T) p :=
  isInCharacteristic_of_hom (B.inclusion.map T.hom) p hS

/-- **The twisted Frobenius of a base change**, `Θ_T = Ψ × F_T^n : X ×_k T ⟶ X ×_k T`. -/
def twistedBaseChangeMap (T : BigFppfOver B (Spec (.of k)) hk) :
    baseChange B hX hk f T ⟶ baseChange B hX hk f T :=
  pullback.map (B.inclusion.map f) (B.inclusion.map T.hom) (B.inclusion.map f)
    (B.inclusion.map T.hom) Ψ
    (absoluteFrobeniusPow _ p (isInCharacteristic_testScheme B hk p hS T) n)
    (absoluteFrobeniusPow (Spec (.of k)) p hS n) hΨ.symm
    (absoluteFrobeniusPow_naturality (B.inclusion.map T.hom) p
      (isInCharacteristic_testScheme B hk p hS T) hS n).symm

/-- The first projection `X_T ⟶ X` intertwines `Θ_T` with `Ψ`. -/
@[reassoc (attr := simp)]
theorem twistedBaseChangeMap_fst (T : BigFppfOver B (Spec (.of k)) hk) :
    twistedBaseChangeMap B hX hk f p hS n Ψ hΨ T ≫
        pullback.fst (B.inclusion.map f) (B.inclusion.map T.hom) =
      pullback.fst (B.inclusion.map f) (B.inclusion.map T.hom) ≫ Ψ :=
  pullback.lift_fst _ _ _

/-- The second projection `X_T ⟶ T` intertwines `Θ_T` with `F_T^n`. -/
@[reassoc (attr := simp)]
theorem twistedBaseChangeMap_snd (T : BigFppfOver B (Spec (.of k)) hk) :
    twistedBaseChangeMap B hX hk f p hS n Ψ hΨ T ≫
        pullback.snd (B.inclusion.map f) (B.inclusion.map T.hom) =
      pullback.snd (B.inclusion.map f) (B.inclusion.map T.hom) ≫
        absoluteFrobeniusPow _ p (isInCharacteristic_testScheme B hk p hS T) n :=
  pullback.lift_snd _ _ _

/-- `Θ` is natural in the test scheme. -/
theorem baseChangeMap_twistedBaseChangeMap {T U : BigFppfOver B (Spec (.of k)) hk} (g : T ⟶ U) :
    baseChangeMap B hX hk f g ≫ twistedBaseChangeMap B hX hk f p hS n Ψ hΨ U =
      twistedBaseChangeMap B hX hk f p hS n Ψ hΨ T ≫ baseChangeMap B hX hk f g := by
  apply pullback.hom_ext
  · simp only [baseChangeMap, Category.assoc, twistedBaseChangeMap_fst, pullback.lift_fst_assoc,
      pullback.lift_fst, Category.comp_id]
  · simp only [baseChangeMap, Category.assoc, twistedBaseChangeMap_snd, pullback.lift_snd_assoc,
      pullback.lift_snd, twistedBaseChangeMap_snd_assoc]
    rw [absoluteFrobeniusPow_naturality (B.inclusion.map g.left) p
      (isInCharacteristic_testScheme B hk p hS T) (isInCharacteristic_testScheme B hk p hS U) n]

/-- `Θ^*` commutes with pullback along a morphism of test schemes. -/
theorem schemePullbackClass_twistedBaseChangeMap_picardMap {T U : BigFppfOver B (Spec (.of k)) hk}
    (g : T ⟶ U) (x : picardAt B hX hk f U) :
    Stacks.Picard.schemePullbackClass (twistedBaseChangeMap B hX hk f p hS n Ψ hΨ T)
        (picardMap B hX hk f g x) =
      picardMap B hX hk f g
        (Stacks.Picard.schemePullbackClass (twistedBaseChangeMap B hX hk f p hS n Ψ hΨ U) x) := by
  change Stacks.Picard.schemePullbackClass (twistedBaseChangeMap B hX hk f p hS n Ψ hΨ T)
      (Stacks.Picard.schemePullbackClass (baseChangeMap B hX hk f g) x) =
    Stacks.Picard.schemePullbackClass (baseChangeMap B hX hk f g)
      (Stacks.Picard.schemePullbackClass (twistedBaseChangeMap B hX hk f p hS n Ψ hΨ U) x)
  rw [Stacks.Picard.schemePullbackClass_comp, Stacks.Picard.schemePullbackClass_comp,
    baseChangeMap_twistedBaseChangeMap]

/-- **`Θ^*` on the presheaf `T ↦ Pic(X_T)`.** -/
def twistedPicardPresheafMap : picardPresheaf B hX hk f ⟶ picardPresheaf B hX hk f where
  app T := TypeCat.ofHom
    (Stacks.Picard.schemePullbackClass (twistedBaseChangeMap B hX hk f p hS n Ψ hΨ T.unop))
  naturality {T U} g := by
    ext x
    exact schemePullbackClass_twistedBaseChangeMap_picardMap B hX hk f p hS n Ψ hΨ g.unop x

/-- **`Θ^*` on the Picard functor**: the sheafification of `twistedPicardPresheafMap`. -/
def twistedPicardMap : picardFunctor B hX hk f ⟶ picardFunctor B hX hk f :=
  sheafifyMap (BigFppfOver.topology B (Spec (.of k)) hk)
    (twistedPicardPresheafMap B hX hk f p hS n Ψ hΨ)

/-- `Θ^*` on the Picard functor extends `Θ^*` on Picard groups of base changes. -/
theorem twistedPicardMap_toPicardFunctor (T : BigFppfOver B (Spec (.of k)) hk)
    (x : picardAt B hX hk f T) :
    (twistedPicardMap B hX hk f p hS n Ψ hΨ).app (op T)
        ((toPicardFunctor B hX hk f).app (op T) x) =
      (toPicardFunctor B hX hk f).app (op T)
        (Stacks.Picard.schemePullbackClass (twistedBaseChangeMap B hX hk f p hS n Ψ hΨ T) x) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality
    (BigFppfOver.topology B (Spec (.of k)) hk)
    (twistedPicardPresheafMap B hX hk f p hS n Ψ hΨ)) (op T)) x).symm

end Presheaf

section Curve

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk) (p : ℕ) [Fact p.Prime]
  (hS : IsInCharacteristic (Spec (.of k)) p) (n : ℕ) (Ψ : X ⟶ X)
  (hΨ : Ψ ≫ B.inclusion.map f = B.inclusion.map f ≫ absoluteFrobeniusPow (Spec (.of k)) p hS n)
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 (Spec (.of k)))
  [IsCurve k (B.inclusion.map f)] [IsProjectiveVariety k (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)]

include σ hσ in
/-- `Θ^*` on the Picard functor of a smooth projective curve with a rational point is additive:
every point is the class of an invertible module on the base change ([Stacks, Tag 0B9N]). -/
theorem twistedPicardMap_add (T : BigFppfOver B (Spec (.of k)) hk)
    (a b : (picardFunctor B hX hk f).obj (op T)) :
    (twistedPicardMap B hX hk f p hS n Ψ hΨ).app (op T) (a + b) =
      (twistedPicardMap B hX hk f p hS n Ψ hΨ).app (op T) a +
        (twistedPicardMap B hX hk f p hS n Ψ hΨ).app (op T) b := by
  have hsurj := surjective_toPicardFunctorHom B hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) T
  obtain ⟨x, rfl⟩ := hsurj a
  obtain ⟨y, rfl⟩ := hsurj b
  rw [← map_add, toPicardFunctorHom_apply, toPicardFunctorHom_apply, toPicardFunctorHom_apply,
    twistedPicardMap_toPicardFunctor, twistedPicardMap_toPicardFunctor,
    twistedPicardMap_toPicardFunctor, Stacks.Picard.schemePullbackClass_add,
    toPicardFunctor_app_add]

include σ hσ in
/-- `Θ^*` on the Picard functor of a smooth projective curve with a rational point preserves
zero. -/
theorem twistedPicardMap_zero (T : BigFppfOver B (Spec (.of k)) hk) :
    (twistedPicardMap B hX hk f p hS n Ψ hΨ).app (op T) 0 = 0 := by
  have h := twistedPicardMap_add B hX hk f p hS n Ψ hΨ σ hσ T 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

include σ hσ in
/-- **`Θ^*` factors through an endomorphism of the test scheme absorbed by Frobenius.** If an
endomorphism `e` of `T` over `k` satisfies `e ≫ F_T^n = F_T^n`, then `Θ_T = e_{X} ≫ Θ_T`, so
`Θ^*` on `Pic_{X/k}(T)` is followed by restriction along `e` without change. -/
theorem twistedPicardMap_eq_map_of_comp_absoluteFrobeniusPow {T : BigFppfOver B (Spec (.of k)) hk}
    (e : T ⟶ T) (he : B.inclusion.map e.left ≫
      absoluteFrobeniusPow _ p (isInCharacteristic_testScheme B hk p hS T) n =
        absoluteFrobeniusPow _ p (isInCharacteristic_testScheme B hk p hS T) n)
    (ζ : (picardFunctor B hX hk f).obj (op T)) :
    (picardFunctor B hX hk f).map e.op ((twistedPicardMap B hX hk f p hS n Ψ hΨ).app (op T) ζ) =
      (twistedPicardMap B hX hk f p hS n Ψ hΨ).app (op T) ζ := by
  have hΘ : baseChangeMap B hX hk f e ≫ twistedBaseChangeMap B hX hk f p hS n Ψ hΨ T =
      twistedBaseChangeMap B hX hk f p hS n Ψ hΨ T := by
    apply pullback.hom_ext
    · simp only [baseChangeMap, Category.assoc, twistedBaseChangeMap_fst, pullback.lift_fst_assoc,
        Category.comp_id]
    · simp only [baseChangeMap, Category.assoc, twistedBaseChangeMap_snd, pullback.lift_snd_assoc]
      rw [he]
      rfl
  obtain ⟨L, rfl⟩ := surjective_toPicardFunctorHom B hX hk f σ hσ
    (isIso_baseChangeProj_c_of_isCurve B hX hk f σ hσ) T ζ
  rw [toPicardFunctorHom_apply, twistedPicardMap_toPicardFunctor]
  refine (toPicardFunctor_app_naturality B hX hk f e
    (Stacks.Picard.schemePullbackClass (twistedBaseChangeMap B hX hk f p hS n Ψ hΨ T) L)).symm.trans
    ?_
  congr 1
  change Stacks.Picard.schemePullbackClass (baseChangeMap B hX hk f e)
      (Stacks.Picard.schemePullbackClass (twistedBaseChangeMap B hX hk f p hS n Ψ hΨ T) L) = _
  rw [Stacks.Picard.schemePullbackClass_comp, hΘ]

variable [(picardFunctor B hX hk f).IsRepresentable]

/-- **`Θ^*` on the Picard scheme**, by Yoneda. -/
def twistedPicardSchemeHom : picardSchemeOver B hX hk f ⟶ picardSchemeOver B hX hk f :=
  (picardHomEquiv B hX hk f).symm
    ((twistedPicardMap B hX hk f p hS n Ψ hΨ).app _ (universalPoint B hX hk f))

omit [IsCurve k (B.inclusion.map f)] [IsProjectiveVariety k (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] in
/-- The endomorphism of the Picard scheme classifies `Θ^*` of the classified point. -/
theorem picardHomEquiv_comp_twistedPicardSchemeHom {T : BigFppfOver B (Spec (.of k)) hk}
    (x : T ⟶ picardSchemeOver B hX hk f) :
    picardHomEquiv B hX hk f (x ≫ twistedPicardSchemeHom B hX hk f p hS n Ψ hΨ) =
      (twistedPicardMap B hX hk f p hS n Ψ hΨ).app (op T) (picardHomEquiv B hX hk f x) := by
  have hx : picardHomEquiv B hX hk f x =
      (picardFunctor B hX hk f).map x.op (universalPoint B hX hk f) := by
    rw [← (picardFunctor B hX hk f).representableBy.homEquiv_comp x (𝟙 _), Category.comp_id]
  rw [(picardFunctor B hX hk f).representableBy.homEquiv_comp, twistedPicardSchemeHom,
    Equiv.apply_symm_apply, hx]
  exact (NatTrans.naturality_apply (twistedPicardMap B hX hk f p hS n Ψ hΨ) x.op
    (universalPoint B hX hk f)).symm

end Curve

section Jacobian

variable {k : Type u} [Field k] (B : BigFppfSite.{u}) {X : Scheme.{u}} (hX : B.Contains X)
  (hk : B.Contains (Spec (.of k))) (f : B.obj hX ⟶ B.obj hk) (p : ℕ) [Fact p.Prime]
  (hS : IsInCharacteristic (Spec (.of k)) p) (n : ℕ) (Ψ : X ⟶ X)
  (hΨ : Ψ ≫ B.inclusion.map f = B.inclusion.map f ≫ absoluteFrobeniusPow (Spec (.of k)) p hS n)
  [IsCurve k (B.inclusion.map f)] [GeometricallyIrreducible (B.inclusion.map f)]
  [Smooth (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [IsProjectiveVariety k (B.inclusion.map f)]
  (σ : Spec (.of k) ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 (Spec (.of k)))
  [(picardFunctor B hX hk f).IsRepresentable] [IsSepClosed k]

/-- **`Θ^*` maps `Pic^0_{X/k}` into itself.** The image of the connected `Pic^0_{X/k}` under the
endomorphism of the Picard scheme is connected and contains the zero point, and `Pic^0_{X/k}` is
open and closed. -/
theorem exists_twistedJacobianHom :
    ∃ F : picardSchemeDegreeComponent B hX hk f σ hσ 0 ⟶
        picardSchemeDegreeComponent B hX hk f σ hσ 0,
      F ≫ picardSchemeDegreeComponentι B hX hk f σ hσ 0 =
        picardSchemeDegreeComponentι B hX hk f σ hσ 0 ≫
          twistedPicardSchemeHom B hX hk f p hS n Ψ hΨ := by
  set ιJ := picardSchemeDegreeComponentι B hX hk f σ hσ 0
  set ν := twistedPicardSchemeHom B hX hk f p hS n Ψ hΨ
  refine (exists_comp_picardSchemeDegreeComponentι_iff B hX hk f σ hσ (ιJ ≫ ν) 0).mpr
    ((range_subset_picardDegreeLocus_iff B hX hk f σ hσ (ιJ ≫ ν) 0).mp ?_)
  obtain ⟨-, -, hirr⟩ := universallyClosed_picardSchemeDegreeComponent_zero B hX hk f σ hσ
  have hconn : _root_.IsPreconnected (Set.range (B.inclusion.map (ιJ ≫ ν).left)) := by
    simpa only [Set.image_univ] using
      (IsPreirreducible.isPreconnected (@IrreducibleSpace.isIrreducible_univ _ _ hirr).2).image
        (B.inclusion.map (ιJ ≫ ν).left) (B.inclusion.map (ιJ ≫ ν).left).continuous.continuousOn
  refine hconn.subset_isClopen (isClopen_picardDegreeLocus B hX hk f σ hσ 0) ?_
  -- the zero point
  let T₀ : BigFppfOver B (Spec (.of k)) hk := fieldObj B hk k hk
  let φ₀ : T₀ ⟶ picardSchemeOver B hX hk f := (picardHomEquiv B hX hk f).symm 0
  have hφ₀ : ∀ t, curveFibreDegree B hX hk f σ hσ T₀ (picardHomEquiv B hX hk f φ₀) t = 0 := by
    rw [Equiv.apply_symm_apply]
    exact (degreeZeroAddSubgroup B hX hk f σ hσ T₀).zero_mem
  obtain ⟨ψ₀, hψ₀⟩ := (exists_comp_picardSchemeDegreeComponentι_iff B hX hk f σ hσ φ₀ 0).mpr hφ₀
  have hfix : ψ₀ ≫ ιJ ≫ ν = φ₀ := by
    apply (picardHomEquiv B hX hk f).injective
    rw [← Category.assoc, picardHomEquiv_comp_twistedPicardSchemeHom, hψ₀,
      Equiv.apply_symm_apply, twistedPicardMap_zero B hX hk f p hS n Ψ hΨ σ hσ]
  obtain ⟨t₀⟩ : Nonempty ((BigFppfOver.toScheme B (Spec (.of k)) hk).obj T₀) :=
    inferInstanceAs (Nonempty (Spec (.of k)))
  refine ⟨B.inclusion.map φ₀.left t₀, ⟨B.inclusion.map ψ₀.left t₀, ?_⟩, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ← Functor.map_comp, ← Over.comp_left, hfix]
  · exact (range_subset_picardDegreeLocus_iff B hX hk f σ hσ φ₀ 0).mpr hφ₀ ⟨t₀, rfl⟩

/-- **The twisted Frobenius of `Pic^0_{X/k}`** in the site. -/
def twistedJacobianHom :
    picardSchemeDegreeComponent B hX hk f σ hσ 0 ⟶ picardSchemeDegreeComponent B hX hk f σ hσ 0 :=
  (exists_twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ).choose

/-- The twisted Frobenius of `Pic^0_{X/k}` is the restriction of `twistedPicardSchemeHom` along
the inclusion of `Pic^0_{X/k}` into the Picard scheme. -/
theorem twistedJacobianHom_comp_ι :
    twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ ≫ picardSchemeDegreeComponentι B hX hk f σ hσ 0 =
      picardSchemeDegreeComponentι B hX hk f σ hσ 0 ≫
        twistedPicardSchemeHom B hX hk f p hS n Ψ hΨ :=
  (exists_twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ).choose_spec

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts in
/-- On `T`-points the twisted Frobenius of `Pic^0_{X/k}` is `Θ^*`. -/
theorem degreeZeroHomAddEquiv_comp_twistedJacobianHom {T : BigFppfOver B (Spec (.of k)) hk}
    (x : T ⟶ picardSchemeDegreeComponent B hX hk f σ hσ 0) :
    letI := jacobianGrpObj B hX hk f σ hσ
    (degreeZeroHomAddEquiv B hX hk f σ hσ T
        (Additive.ofMul (x ≫ twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ)) :
          (picardFunctor B hX hk f).obj (op T)) =
      (twistedPicardMap B hX hk f p hS n Ψ hΨ).app (op T)
        (degreeZeroHomAddEquiv B hX hk f σ hσ T (Additive.ofMul x)) := by
  change picardHomEquiv B hX hk f ((x ≫ twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ) ≫
      picardSchemeDegreeComponentι B hX hk f σ hσ 0) =
    (twistedPicardMap B hX hk f p hS n Ψ hΨ).app (op T)
      (picardHomEquiv B hX hk f (x ≫ picardSchemeDegreeComponentι B hX hk f σ hσ 0))
  rw [Category.assoc, twistedJacobianHom_comp_ι, ← Category.assoc,
    picardHomEquiv_comp_twistedPicardSchemeHom]

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts in
/-- The twisted Frobenius of `Pic^0_{X/k}` is a homomorphism of group objects: on points it is
`Θ^*`, which is additive. -/
theorem isMonHom_twistedJacobianHom :
    letI := jacobianGrpObj B hX hk f σ hσ
    IsMonHom (twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ) := by
  let := jacobianGrpObj B hX hk f σ hσ
  set F := twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ
  set N := twistedPicardMap B hX hk f p hS n Ψ hΨ
  have key : ∀ {T : BigFppfOver B (Spec (.of k)) hk}
      (x y : T ⟶ picardSchemeDegreeComponent B hX hk f σ hσ 0)
      (h : (N.app (op T) (degreeZeroHomAddEquiv B hX hk f σ hσ T (Additive.ofMul x)) :
          (picardFunctor B hX hk f).obj (op T)) =
        degreeZeroHomAddEquiv B hX hk f σ hσ T (Additive.ofMul y)), x ≫ F = y := by
    intro T x y h
    apply Additive.ofMul.injective
    apply (degreeZeroHomAddEquiv B hX hk f σ hσ T).injective
    apply Subtype.ext
    rwa [degreeZeroHomAddEquiv_comp_twistedJacobianHom]
  constructor
  · refine key _ _ ?_
    have h1 : (η[picardSchemeDegreeComponent B hX hk f σ hσ 0] :
        𝟙_ (BigFppfOver B (Spec (.of k)) hk) ⟶ _) = 1 := by
      rw [CategoryTheory.Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    rw [h1, ofMul_one, map_zero, ZeroMemClass.coe_zero,
      twistedPicardMap_zero B hX hk f p hS n Ψ hΨ σ hσ]
  · have hμ : (μ[picardSchemeDegreeComponent B hX hk f σ hσ 0]) =
        fst _ _ * snd _ _ := by
      rw [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp]
    have hFF : (F ⊗ₘ F) ≫ μ[picardSchemeDegreeComponent B hX hk f σ hσ 0] =
        (fst _ _ ≫ F) * (snd _ _ ≫ F) := by
      rw [CategoryTheory.Hom.mul_def]
      congr 1
    rw [hFF]
    refine key _ _ ?_
    rw [hμ, ofMul_mul, ofMul_mul, map_add, map_add, AddSubgroup.coe_add, AddSubgroup.coe_add,
      twistedPicardMap_add B hX hk f p hS n Ψ hΨ σ hσ,
      ← degreeZeroHomAddEquiv_comp_twistedJacobianHom,
      ← degreeZeroHomAddEquiv_comp_twistedJacobianHom]

/-- **The Frobenius endomorphism of the Jacobian** `J = Pic^0_{X/k}` over `k` induced by `Ψ`. -/
def jacobianFrobenius :
    (jacobianGrp B hX hk f σ hσ).X ⟶ (jacobianGrp B hX hk f σ hσ).X :=
  (Over.post (X := B.obj hk) B.inclusion).map (twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ)

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  Functor.Monoidal.ofChosenFiniteProducts in
/-- The Frobenius endomorphism of the Jacobian is a homomorphism. -/
instance isMonHom_jacobianFrobenius :
    IsMonHom (jacobianFrobenius B hX hk f p hS n Ψ hΨ σ hσ) := by
  have := preservesFiniteProducts_overPost_bigFppfInclusion B (Spec (.of k)) hk
  let := jacobianGrpObj B hX hk f σ hσ
  have := isMonHom_twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ
  exact Functor.map.instIsMonHom (F := Over.post (X := B.obj hk) B.inclusion)
    (f := twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ)

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  Functor.Monoidal.ofChosenFiniteProducts in
/-- On morphisms from a test scheme, the Frobenius of the Jacobian is `Θ^*`. -/
theorem jacobianHomAddEquiv_comp_jacobianFrobenius (T : BigFppfOver B (Spec (.of k)) hk)
    (z : (Over.post (X := B.obj hk) B.inclusion).obj T ⟶
      (Over.post (X := B.obj hk) B.inclusion).obj (picardSchemeDegreeComponent B hX hk f σ hσ 0)) :
    (jacobianHomAddEquiv B hX hk f σ hσ T
        (Additive.ofMul (z ≫ (Over.post (X := B.obj hk) B.inclusion).map
          (twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ))) :
          (picardFunctor B hX hk f).obj (op T)) =
      (twistedPicardMap B hX hk f p hS n Ψ hΨ).app (op T)
        (jacobianHomAddEquiv B hX hk f σ hσ T (Additive.ofMul z)) := by
  let hF := fullyFaithful_overPost_bigFppfInclusion B (Spec (.of k)) hk
  have hpre : hF.preimage (z ≫ (Over.post (X := B.obj hk) B.inclusion).map
        (twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ)) =
      hF.preimage z ≫ twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ :=
    hF.map_injective (by rw [hF.map_preimage, Functor.map_comp, hF.map_preimage])
  change (degreeZeroHomAddEquiv B hX hk f σ hσ T
      (Additive.ofMul (hF.preimage (z ≫ (Over.post (X := B.obj hk) B.inclusion).map
        (twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ)))) :
        (picardFunctor B hX hk f).obj (op T)) =
    (twistedPicardMap B hX hk f p hS n Ψ hΨ).app (op T)
      (degreeZeroHomAddEquiv B hX hk f σ hσ T (Additive.ofMul (hF.preimage z)))
  rw [hpre]
  exact degreeZeroHomAddEquiv_comp_twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ _

omit [GeometricallyIrreducible (B.inclusion.map f)] [IsProper (B.inclusion.map f)]
  [(picardFunctor B hX hk f).IsRepresentable] [IsSepClosed k] in
/-- At `Spec k` the invertible module representing `Θ^*` of a point is `Θ^*` of the invertible
module representing it. -/
theorem picardAddEquivOfSubsingleton_symm_twistedPicardMap
    (ξ : (picardFunctor B hX hk f).obj (op (fieldObj B hk k hk))) :
    (picardAddEquivOfSubsingleton B hX hk f σ hσ (isIso_c_of_isCurve B hX hk f σ hσ)
        (fieldObj B hk k hk)).symm ((twistedPicardMap B hX hk f p hS n Ψ hΨ).app _ ξ) =
      Stacks.Picard.schemePullbackClass
        (twistedBaseChangeMap B hX hk f p hS n Ψ hΨ (fieldObj B hk k hk))
        ((picardAddEquivOfSubsingleton B hX hk f σ hσ (isIso_c_of_isCurve B hX hk f σ hσ)
          (fieldObj B hk k hk)).symm ξ) := by
  set e := picardAddEquivOfSubsingleton B hX hk f σ hσ (isIso_c_of_isCurve B hX hk f σ hσ)
    (fieldObj B hk k hk)
  obtain ⟨L, rfl⟩ := e.surjective ξ
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_eq]
  exact twistedPicardMap_toPicardFunctor B hX hk f p hS n Ψ hΨ _ L

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  Functor.Monoidal.ofChosenFiniteProducts in
/-- **On rational points, the Frobenius of the Jacobian is `Ψ^*` on `Pic^0(X)`**, read in the model
`Stacks.Picard.ofScheme` of the Picard group. -/
theorem jacobianPointsAddEquiv_comp_jacobianFrobenius (hdim : topologicalKrullDim X ≤ 1)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ (jacobianGrp B hX hk f σ hσ).X) :
    (Stacks.GluePicard.picardModelAddEquiv X.toRingedSpace).symm
        (jacobianPointsAddEquiv B hX hk f σ hσ hdim
          (Additive.ofMul (x ≫ jacobianFrobenius B hX hk f p hS n Ψ hΨ σ hσ))).val =
      Stacks.Picard.schemePullbackClass Ψ
        ((Stacks.GluePicard.picardModelAddEquiv X.toRingedSpace).symm
          (jacobianPointsAddEquiv B hX hk f σ hσ hdim (Additive.ofMul x)).val) := by
  set T₀ := fieldObj B hk k hk
  set eT := picardAddEquivOfSubsingleton B hX hk f σ hσ (isIso_c_of_isCurve B hX hk f σ hσ) T₀
  set E := jacobianPointsAddEquiv B hX hk f σ hσ hdim
  set E1 := jacobianPointsAddEquivFieldSelf B hX hk f σ hσ
  set E2 := picardDegreeZeroFieldSelfAddEquiv B hX hk f hdim
  set mX := Stacks.GluePicard.picardModelAddEquiv X.toRingedSpace
  set mK := Stacks.GluePicard.picardModelAddEquiv (baseChange B hX hk f T₀).toRingedSpace
  set fst₀ := pullback.fst (B.inclusion.map f) (B.inclusion.map T₀.hom)
  have hE2 : ∀ c, (E2 c : schemePicard _) = mK (Stacks.Picard.schemePullbackClass fst₀
      (mX.symm c.val)) := fun c => rfl
  have hE1 : ∀ y : 𝟙_ (Over (Spec (.of k))) ⟶ (jacobianGrp B hX hk f σ hσ).X,
      (E1 (Additive.ofMul y) : schemePicard _) =
        mK (eT.symm (jacobianHomAddEquiv B hX hk f σ hσ T₀
          (Additive.ofMul (Stacks.Groupoids.fieldStructureHom k ≫ y)))) := fun y => rfl
  have hEE : ∀ y, E2 (E y) = E1 y := fun y => E2.apply_symm_apply (E1 y)
  -- the comparison at `Spec k`
  have hfield : (E1 (Additive.ofMul (x ≫ jacobianFrobenius B hX hk f p hS n Ψ hΨ σ hσ)) :
        schemePicard _) =
      mK (Stacks.Picard.schemePullbackClass
        (twistedBaseChangeMap B hX hk f p hS n Ψ hΨ T₀)
        (eT.symm (jacobianHomAddEquiv B hX hk f σ hσ T₀
          (Additive.ofMul (Stacks.Groupoids.fieldStructureHom k ≫ x))))) := by
    rw [hE1, ← picardAddEquivOfSubsingleton_symm_twistedPicardMap B hX hk f p hS n Ψ hΨ σ hσ]
    congr 2
    exact jacobianHomAddEquiv_comp_jacobianFrobenius B hX hk f p hS n Ψ hΨ σ hσ T₀
      (Stacks.Groupoids.fieldStructureHom k ≫ x)
  have h1 := congrArg Subtype.val
    (hEE (Additive.ofMul (x ≫ jacobianFrobenius B hX hk f p hS n Ψ hΨ σ hσ)))
  have h2 := congrArg Subtype.val (hEE (Additive.ofMul x))
  rw [hE2, hfield] at h1
  rw [hE2, hE1] at h2
  have h3 := mK.injective h1
  rw [← mK.injective h2, Stacks.Picard.schemePullbackClass_comp, twistedBaseChangeMap_fst,
    ← Stacks.Picard.schemePullbackClass_comp] at h3
  exact (Stacks.Picard.schemePullbackClassAddEquiv (fieldSelfIso B hX hk f)).injective h3

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  Functor.Monoidal.ofChosenFiniteProducts in
/-- **The Frobenius of the Jacobian kills tangent vectors at the identity.** A tangent vector
`v : Spec κ(e)[ε] ⟶ J` is a point of `Pic^0_{X/k}` over the dual numbers; `Θ^*` of it factors
through the closed point of `Spec κ(e)[ε]`, since the Frobenius of the dual numbers does, and
the restriction of `v` to the closed point is the identity point. -/
theorem tangent_comp_jacobianFrobenius [IsAlgClosed k] (hn : 0 < n) [CharP k p]
    (s : Spec (.of k))
    (v : DottedTangentArrow (jacobianGrp B hX hk f σ hσ).X.hom
      ((η[(jacobianGrp B hX hk f σ hσ).X]).left s)) :
    (Over.homMk v.val v.property.2 : Over.mk (dualNumberBasePoint
        (jacobianGrp B hX hk f σ hσ).X.hom ((η[(jacobianGrp B hX hk f σ hσ).X]).left s)) ⟶
        (jacobianGrp B hX hk f σ hσ).X) ≫ jacobianFrobenius B hX hk f p hS n Ψ hΨ σ hσ = 1 := by
  let A := (jacobianGrp B hX hk f σ hσ).X
  let e : A.left := (η[A]).left s
  let K := A.left.residueField e
  let ρ : Spec (.of K) ⟶ Spec (.of k) :=
    Spec.map (A.hom.residueFieldMap e) ≫ (Spec (.of k)).fromSpecResidueField (A.hom e)
  let πK : Spec (.of (DualNumber K)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))
  have hA : B.Contains A.left := (picardSchemeDegreeComponent B hX hk f σ hσ 0).left.property
  have hK : B.Contains (Spec (.of K)) := BigFppfSite.residueField_spec_contains B hA e
  have : Module.Finite K (DualNumber K) := inferInstanceAs (Module.Finite K (K × K))
  have : LocallyOfFiniteType πK := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hD : B.Contains (Spec (.of (DualNumber K))) :=
    (Scheme.size_le_of_locallyOfFiniteType πK).trans_lt hK
  -- the test schemes `Spec κ(e)` and `Spec κ(e)[ε]` over `k`
  let T₀ : BigFppfOver B (Spec (.of k)) hk :=
    Over.mk (ObjectProperty.homMk (X := B.obj hK) (Y := B.obj hk) ρ)
  let T₁ : BigFppfOver B (Spec (.of k)) hk :=
    Over.mk (ObjectProperty.homMk (X := B.obj hD) (Y := B.obj hk)
      (dualNumberBasePoint A.hom e))
  have hjρ : dualNumberClosedPoint A.left e ≫ dualNumberBasePoint A.hom e = ρ := by
    change dualNumberClosedPoint A.left e ≫ πK ≫ ρ = ρ
    rw [← Category.assoc]
    convert Category.id_comp ρ
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
  let j : T₀ ⟶ T₁ := Over.homMk (ObjectProperty.homMk (dualNumberClosedPoint A.left e))
    (B.inclusion.map_injective (by rwa [Functor.map_comp]))
  let π : T₁ ⟶ T₀ := Over.homMk (ObjectProperty.homMk πK) rfl
  -- the Frobenius of the dual numbers factors through the closed point
  have hcharK : CharP K p := charP_of_injective_ringHom
    ((Scheme.ΓSpecIso (.of k)).inv ≫ A.hom.appTop ≫ A.left.Γevaluation e).hom.injective p
  have he : B.inclusion.map (π ≫ j).left ≫
      absoluteFrobeniusPow _ p (isInCharacteristic_testScheme B hk p hS T₁) n =
        absoluteFrobeniusPow _ p (isInCharacteristic_testScheme B hk p hS T₁) n := by
    have : CharP (DualNumber K) p := charP_of_injective_algebraMap
      (TrivSqZeroExt.inl_injective (M := K)) p
    have hD' : IsInCharacteristic (Spec (.of (DualNumber K))) p :=
      isInCharacteristic_spec (DualNumber K) p (CharP.cast_eq_zero _ p)
    have hF := specMap_eq_absoluteFrobeniusPow (iterateFrobenius (DualNumber K) p n) p n hD'
      (fun a => iterateFrobenius_def p n a)
    change (πK ≫ dualNumberClosedPoint A.left e) ≫ absoluteFrobeniusPow _ p hD' n =
      absoluteFrobeniusPow _ p hD' n
    rw [← hF]
    change (Spec.map _ ≫ Spec.map _) ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    change TrivSqZeroExt.inl (TrivSqZeroExt.fst (x ^ p ^ n)) = x ^ p ^ n
    rw [TrivSqZeroExt.pow_charP_eq_inl p n hn x, TrivSqZeroExt.fst_inl]
  -- the tangent vector as a morphism from the test scheme `Spec κ(e)[ε]`
  let vh : (Over.post (X := B.obj hk) B.inclusion).obj T₁ ⟶ A := Over.homMk v.val v.property.2
  have := isAbelianVariety_jacobian B hX hk f σ hσ
  -- its restriction to the closed point is the identity point
  have hpt : A.left.fromSpecResidueField e = ρ ≫ (η[A]).left := by
    refine ext_of_apply_closedPoint_eq_of_comp_eq A.hom
      (Stacks.Groupoids.isClosed_singleton_unit_left A s) ?_ ?_ ?_
    · exact Scheme.fromSpecResidueField_apply _ _
    · change (η[A]).left (ρ (IsLocalRing.closedPoint K)) = e
      rw [Subsingleton.elim (ρ (IsLocalRing.closedPoint K)) s]
    · have hw : (η[A]).left ≫ A.hom = 𝟙 _ := (η[A]).w
      calc A.left.fromSpecResidueField e ≫ A.hom =
            Spec.map (A.hom.residueFieldMap e) ≫ (Spec (.of k)).fromSpecResidueField (A.hom e) :=
          (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField A.hom e).symm
        _ = ρ ≫ ((η[A]).left ≫ A.hom) := by rw [hw]; exact (Category.comp_id ρ).symm
        _ = (ρ ≫ (η[A]).left) ≫ A.hom := (Category.assoc _ _ _).symm
  have hj1 : (Over.post (X := B.obj hk) B.inclusion).map j ≫ vh = 1 := by
    apply Over.OverMorphism.ext
    rw [CategoryTheory.Hom.one_def, Over.comp_left, Over.comp_left]
    have hu : (toUnit ((Over.post (X := B.obj hk) B.inclusion).obj T₀)).left = ρ :=
      (Category.comp_id _).symm.trans
        (Over.w (toUnit ((Over.post (X := B.obj hk) B.inclusion).obj T₀)))
    rw [hu]
    exact v.property.1.trans hpt
  have he1 : (Over.post (X := B.obj hk) B.inclusion).map (π ≫ j) ≫ vh = 1 := by
    rw [Functor.map_comp, Category.assoc, hj1, MonObj.comp_one]
  -- `Θ^*` of the point `v` is trivial
  set JE := jacobianHomAddEquiv B hX hk f σ hσ
  have hN := twistedPicardMap_eq_map_of_comp_absoluteFrobeniusPow B hX hk f p hS n Ψ hΨ σ hσ
    (π ≫ j) he (JE T₁ (Additive.ofMul vh)).val
  apply Additive.ofMul.injective
  apply (JE T₁).injective
  apply Subtype.ext
  change (JE T₁ (Additive.ofMul (vh ≫ (Over.post (X := B.obj hk) B.inclusion).map
    (twistedJacobianHom B hX hk f p hS n Ψ hΨ σ hσ)))).val = (JE T₁ (Additive.ofMul 1)).val
  have hres : (picardFunctor B hX hk f).map (π ≫ j).op (JE T₁ (Additive.ofMul vh)).val =
      (JE T₁ (Additive.ofMul ((Over.post (X := B.obj hk) B.inclusion).map (π ≫ j) ≫ vh))).val := by
    rw [jacobianHomAddEquiv_comp B hX hk f σ hσ (π ≫ j) vh]
    rfl
  refine (jacobianHomAddEquiv_comp_jacobianFrobenius B hX hk f p hS n Ψ hΨ σ hσ T₁ vh).trans ?_
  refine hN.symm.trans ?_
  refine (NatTrans.naturality_apply (twistedPicardMap B hX hk f p hS n Ψ hΨ) (π ≫ j).op
    (JE T₁ (Additive.ofMul vh)).val).symm.trans ?_
  rw [hres, he1, ofMul_one, map_zero, ZeroMemClass.coe_zero,
    twistedPicardMap_zero B hX hk f p hS n Ψ hΨ σ hσ]

end Jacobian

end Stacks.PicardFunctor
