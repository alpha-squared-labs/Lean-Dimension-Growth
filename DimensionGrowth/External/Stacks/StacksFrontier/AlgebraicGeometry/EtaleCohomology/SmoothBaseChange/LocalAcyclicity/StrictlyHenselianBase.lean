/- Modified by DimensionGrowth from Stacks ea58435651f8d008abd1b5ec5e534e75a56957bb. -/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.LocalAcyclicity.StrictlyHenselianBaseCohomology

/-!
# Local acyclicity of a smooth morphism over its own strict henselization

Let `f : X ⟶ S` be a smooth morphism and `x` a geometric point of `X` such that the structure
morphism of the strict henselization of `S` at `f(x)` is an isomorphism. Then `f` is locally
acyclic at `x` relative to the constant sheaf `ℤ/nℤ`, for `n` invertible on `S`.

## Main results

* `isLocallyAcyclicAt_of_smooth_of_isIso_strictHenselizationToBase`: a smooth morphism over a
  base equal to its own strict henselization is locally acyclic for `ℤ/nℤ` with `n` invertible.

## References

* [Stacks Project, Tag 0GJQ](https://stacks.math.columbia.edu/tag/0GJQ)
* [Stacks Project, Tag 0EZU](https://stacks.math.columbia.edu/tag/0EZU)
* [Stacks Project, Tag 0EYU](https://stacks.math.columbia.edu/tag/0EYU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

namespace Stacks.EtaleCohomology.SmoothBaseChange

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

variable {B : BigEtaleSite.{u}}

private theorem isIso_vanishingCyclesMap_constant_of_restriction
    {X T : Scheme.{u}} (hX : B.Contains X) (x : GeometricPoint X)
    (q : T ⟶ strictHenselization B X hX x) (A : Ab.{u + 1})
    (h : IsIso ((smallEtaleDerivedGlobalSectionsRestriction q).app
      (smallEtaleConstantComplexAb (strictHenselization B X hX x) A))) :
    IsIso ((vanishingCyclesMap B X hX x q).app (smallEtaleConstantComplexAb X A)) := by
  let p := strictHenselizationToBase B X hX x
  exact (isIso_vanishingCyclesMap_app_iff B X hX x q (smallEtaleConstantComplexAb X A)).2
    ((NatTrans.isIso_app_iff_of_iso (smallEtaleDerivedGlobalSectionsRestriction q)
      (smallEtaleDerivedPullbackAbConstantComplexIso (𝟙 _ ≫ p) A)).2 h)

private theorem localAcyclicity_of_constant_restriction
    {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S) (f : X ⟶ S)
    (x : GeometricPoint X) (A : Ab.{u + 1})
    (h : ∀ t : GeometricPoint (strictHenselization B S hS (x.map f)),
      IsIso ((smallEtaleDerivedGlobalSectionsRestriction
        (vanishingCyclesFibreToStrictHenselization B hX hS f x t)).app
        (smallEtaleConstantComplexAb (strictHenselization B X hX x) A))) :
    IsLocallyAcyclicAt B hX hS f (smallEtaleConstantComplexAb X A) x := by
  intro t
  rw [vanishingCyclesFibreMap_eq]
  exact isIso_vanishingCyclesMap_constant_of_restriction hX x _ A (h t)

/-- **Local acyclicity of a smooth morphism over its own strict henselization.** Let `f : X ⟶ S`
be a smooth morphism of schemes of a big étale site and `x` a geometric point of `X` such that the
structure morphism of the strict henselization of `S` at `f(x)` is an isomorphism, and let `n` be a
positive integer invertible on `S`. Then `f` is locally acyclic at `x` relative to the constant
sheaf `ℤ/nℤ`. -/
theorem isLocallyAcyclicAt_of_smooth_of_isIso_strictHenselizationToBase
    (h0EYS : FlatReducedFibresBaseChange.{u}) (h0EZR : EtaleLocalHigherBaseChange.{u})
    (h0EZS : HigherBaseChangePaste.{u}) (h0F08 : FirstFailureNormalization.{u})
    (h03SC2 : AffineCurveCohomologyVanishing.{u}) (h03SC6 : CurveCohomologyAlgClosedInvariance.{u})
    (h0EYD : ∀ S : Stacks.FundamentalGroup.CodimensionOnePullbackSetup.{u},
      Stacks.FundamentalGroup.IsTamelyRamifiedInCodimensionOne S.U.ι S.f →
      Stacks.FundamentalGroup.IsTamelyRamifiedInCodimensionOne (pullback.fst S.g S.U.ι)
        S.pulledBackCover)
    {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S) (f : X ⟶ S) [Smooth f]
    (x : GeometricPoint X) [IsIso (strictHenselizationToBase B S hS (x.map f))]
    (n : ℕ) (hn0 : 0 < n) (hn : IsUnit (((n : ℤ) : Γ(S, ⊤)))) :
    IsLocallyAcyclicAt B hX hS f (smallEtaleConstantZModComplex X n) x := by
  let A : Ab.{u + 1} := AddCommGrpCat.of (ULift.{u + 1} (ZMod n))
  apply localAcyclicity_of_constant_restriction hX hS f x A
  intro t
  let s := x.map f
  let π := strictHenselizationToBase B S hS s
  let p := strictHenselizationToBase B X hX x
  let qV := vanishingCyclesFibreToStrictHenselization B hX hS f x t
  let g : t.source ⟶ S := t.hom ≫ π
  let Fc := (constantSheaf (smallEtaleTopology t.source) Ab.{u + 1}).obj A
  have : IsAffineHom g := inferInstanceAs (IsAffineHom (t.hom ≫ π))
  have : QuasiSeparated g := IsSeparated.instQuasiSeparated g
  have hbc : ∀ q : ℕ, IsIso ((higherBaseChangeMapAb f g (pullback.fst f g) (pullback.snd f g)
      pullback.condition q).app Fc) := fun q =>
    isIso_higherBaseChangeMapAb_of_smooth_of_zsmul_eq_zero h0EYS h0EZR h0EZS h0F08 h03SC2
      h03SC6 h0EYD f (pullback.fst f g) (pullback.snd f g) g
      (IsPullback.of_hasPullback f g) hn Fc (fun U a => zsmul_constantSheaf_zmod_eq_zero _ n U a) q
  have : NeZero n := ⟨hn0.ne'⟩
  have : Finite A := inferInstanceAs (Finite (ULift.{u + 1} (ZMod n)))
  have hQ : IsIso ((smallEtaleDerivedGlobalSectionsRestriction (pullback.snd (p ≫ f) g)).app
      (smallEtaleConstantComplexAb t.source A)) :=
    isIso_smallEtaleDerivedGlobalSectionsRestriction_pullback_snd_of_isIso_higherBaseChangeMapAb
      hX hS f x g A hbc
  have hqV : IsIso ((smallEtaleDerivedGlobalSectionsRestriction qV).app
      (smallEtaleConstantComplexAb (strictHenselization B X hX x) A)) :=
    isIso_smallEtaleDerivedGlobalSectionsRestriction_vanishingCyclesFibre_snd hX hS f x t A
      (isIso_smallEtaleDerivedGlobalSectionsRestriction_vanishingCyclesFibre_fst hX hS f x t A hQ)
  exact hqV

end Stacks.EtaleCohomology.SmoothBaseChange

end
