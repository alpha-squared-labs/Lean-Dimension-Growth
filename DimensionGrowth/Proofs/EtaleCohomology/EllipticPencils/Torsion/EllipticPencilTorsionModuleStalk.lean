/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticTorsionModuleSheaf
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleModuleStalk

/-! The finite module sheaf of the pencil, its actual elliptic torsion
stalks, and degree-zero compactly supported cohomology of its character
twisted dual. The elliptic group and the parameter open are the ones
of the original equation. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve)
open DimensionGrowth.EllipticArtinSchreier (TwoLevel)
open scoped Classical WeierstrassCurve DimensionGrowth.EllipticArtinSchreier
namespace DimensionGrowth.EllipticHalving

def onTorsionLinear {U V : Type} [AddCommGroup U] [AddCommGroup V] (h : U ≃+ V) (n : ℕ) :
    TwoLevel U n ≃ₗ[ZMod (2^n)] TwoLevel V n := by
  let f : TwoLevel U n ≃+ TwoLevel V n := {
    __ := onTorsion h n
    map_add' := fun u v ↦ Subtype.ext (h.map_add u.val v.val) }
  exact LinearEquiv.ofBijective (f.toAddMonoidHom.toZModLinearMap _) f.bijective

end DimensionGrowth.EllipticHalving

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleLinearHom EtaleCompactSections

variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k) (n : ℕ)
local notation "A" => Ring m d e
local notation "W" => equation m d e
local notation "B" => fullTorsionAlgebra m d e n
local notation "F" => torsionModuleSheaf m d e n
local notation "S" => Spec (CommRingCat.of A)

variable (Ω : Type) [Field Ω] [IsSepClosed Ω] [Algebra (FixedSquareEllipticOpen.Ring m d e) Ω]
local notation "Φ" => AffineEtaleStalk.modulePoint A Ω

/-- The module stalk is linearly the full geometric torsion group of
the given elliptic pencil at the same parameter. -/
def torsionModuleStalk :
    ↑((Φ).sheafFiber.obj F) ≃ₗ[ZMod (2^n)] TwoLevel (W⁄Ω).toAffine.Point n := by
  let P := torsionPointModules m d e n
  letI := EllipticHalving.chartGroup (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
    (halfScalar_spec m d e) (normalizedElliptic m d e) n (FractionRing A) Ω
  letI := EllipticHalving.chartModule (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
    (halfScalar_spec m d e) (normalizedElliptic m d e) n (FractionRing A) Ω
  let f := P.stalkLinearEquiv (Ω := Ω) (inferInstance : Algebra.Etale A B)
  let g := EllipticHalving.fieldLayerLinearEquiv (W).a₂ (W).a₄ (W).a₆ (halfScalar m d e)
    (halfScalar_spec m d e) (normalizedElliptic m d e) n (FractionRing A) Ω
  let h := congrArg (fun V : WeierstrassCurve A ↦ V.map (algebraMap A Ω)) (normalized m d e).symm
  exact f.trans (g.trans (EllipticHalving.onTorsionLinear (EllipticHalving.pointCongr h) n))

theorem geometricTorsionBases : Nonempty (EllipticArtinSchreier.CompatibleTateBases (W⁄Ω).toAffine.Point) := by
  let := EllipticHalving.twoNeZeroAbove (halfScalar m d e) (halfScalar_spec m d e) Ω
  have eq : W⁄Ω = curve (algebraMap A Ω (W).a₂) (algebraMap A Ω (W).a₄) (algebraMap A Ω (W).a₆) :=
    (congrArg (fun V : WeierstrassCurve A ↦ V.map (algebraMap A Ω)) (normalized m d e)).trans
      (EllipticHalving.map_curve _ _ _ _)
  have ell : (W⁄Ω).IsElliptic := inferInstanceAs ((W).map (algebraMap A Ω)).IsElliptic
  rw [eq] at ell ⊢
  exact EllipticArtinSchreier.geometric_compatibleBases _ _ _

theorem torsionModuleStalk_rankTwo : HasRankTwo ((Φ).sheafFiber.obj F) :=
  ⟨((geometricTorsionBases m d e Ω).some.level n).map (torsionModuleStalk m d e n Ω).symm⟩

/-- Over the whole small étale site the finite coefficient sheaf has
local bases of two elements. -/
theorem torsionModuleSheaf_rankTwo : (F).IsLocallyConstantIn (S).smallEtaleTopology HasRankTwo := by
  let et : Algebra.Etale A B := inferInstance
  apply AffineEtaleStalk.represented_module_rankTwo et F ((torsionPointModules m d e n).underlyingSheafIso et)
  intro x
  let L := SeparableClosure (Scheme.residueField S x)
  let p := geometricPoint x
  let φ : A →+* L := (Spec.preimage p).hom
  let := φ.toAlgebra
  have point : Spec.map (CommRingCat.ofHom (algebraMap A L)) = p := Spec.map_preimage p
  exact Eq.mp (congrArg (fun z : Spec (.of L) ⟶ S ↦ HasRankTwo ((Scheme.pointSmallEtale z).sheafFiber.obj F)) point)
    (torsionModuleStalk_rankTwo m d e n L)

variable (k₀ : Type) [Field k₀] [Fintype k₀] [Algebra k₀ k]

abbrev torsionTwistedDual := levelTwistedDual k₀ m d e n F

theorem torsionTwistedDual_rankTwo :
    (torsionTwistedDual m d e n k₀).IsLocallyConstantIn (S).smallEtaleTopology HasRankTwo :=
  levelTwistedDual_rankTwo k₀ m d e n F (torsionModuleSheaf_rankTwo m d e n)

/-- On the explicit projective-line compactification the character-twisted
dual of the actual finite elliptic torsion sheaf has zero compactly
supported degree-zero cohomology. -/
theorem torsionTwistedDual_compactDegreeZero :
    Subsingleton (compactCohomology (parameterCompactification k (fixedSquareDiscriminant m d e)).j
      (torsionTwistedDual m d e n k₀) 0) :=
  projectiveLine_levelTwistedDual_compactDegreeZero k₀ m d e n F (torsionModuleSheaf_rankTwo m d e n)

end DimensionGrowth.FixedSquareEllipticOpen
