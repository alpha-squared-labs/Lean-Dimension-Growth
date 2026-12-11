/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineFiniteShift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineThickening

/-! The closed-line shift over a split nil thickening of a geometric point,
for a residual sheaf present on the parameter scheme itself. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K S : Type) [Field K] [IsAlgClosed K] [CommRing S] [Algebra K S]
  (ε : S →ₐ[K] K) (nil : RingHom.ker ε.toRingHom ≤ nilradical S)
  (m : ℕ) (unit : (m : K) ≠ 0)
local notation "M" => ModuleCat.{0} (ZMod m)
local notation "B" A:arg => Spec (.of A)
local notation "i" => Spec.map (CommRingCat.ofHom ε.toRingHom)
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K S))
local notation "a" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K S)))
local notation "π" A:arg => standardCompactLineProjection A
local notation "T" => standardLineProjectiveCompactification K
local notation "W" => standardLineBaseCompactification K S (T)
local notation "pb" v:arg => arithmeticPullback v M
local notation "H" W':arg d:arg => chartCompactHigherImage W' (ZMod m) d
variable (G : Sheaf (Spec (.of S)).smallEtaleTopology (ModuleCat.{0} (ZMod m)))
local notation "G₀" => (pb (i)).obj G

def closedLineNilResidual_recover : (pb (g)).obj (G₀) ≅ G := by
  letI := nilAugmentation_closed K S ε
  letI := nilAugmentation_surjective K S ε nil
  let e := splitThickeningPushEquivalence (i) (g) (nilAugmentation_section K S ε) (ZMod m)
  let h := ((etaleBaseChange (i)).sheafAdjunctionContinuous M _ _).leftAdjointUniq e.symm.toAdjunction
  exact (pb (g)).mapIso (h.app G) ≪≫ (splitThickeningPullbackIso (i) (g) (nilAugmentation_section K S ε) (ZMod m)).app _ ≪≫ e.counitIso.app G

/-- Compact higher images for an arbitrary residual sheaf on the thick base
are pulled from its restriction to the reduced geometric point. -/
def closedLineNilResidual_higherComparison (d : ℕ) :
    (pb (g)).obj (((H (T) d)).obj ((pb (π K)).obj (G₀))) ≅
      ((H (W) d)).obj ((pb (π S)).obj G) := by
  letI := nilAugmentation_closed K S ε
  letI := nilAugmentation_surjective K S ε nil
  let h := (arithmeticPullbackSquare M (π K) (g) (a) (π S)
    (TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial K S).w).app (G₀) ≪≫
    (pb (π S)).mapIso (closedLineNilResidual_recover K S ε nil m G)
  let e := (extensionByZeroArithmeticIso (standardLineOpenCartesian K S (T)) (ZMod m)).app _ ≪≫
    (extensionByZero (W).j (ZMod m)).mapIso h
  exact splitThickeningHigherIso (i) (g) (nilAugmentation_section K S ε) (ZMod m) (T).p _ d ≪≫
    ((EtaleBaseChange.push (W).p (ZMod m)).rightDerived d).mapIso e

variable [Finite (((Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom ε.toRingHom))).sheafFiber (A := ModuleCat.{0} (ZMod m))).obj G)]

private theorem reducedStalk_finite : Finite (((Scheme.pointSmallEtale (𝟙 (B K))).sheafFiber (A := M)).obj (G₀)) := by
  let e := (arithmeticPullbackStalk (i) M (𝟙 (B K))) ≪≫
    eqToIso (congrArg (fun s : B K ⟶ B S ↦ (Scheme.pointSmallEtale s).sheafFiber (A := M)) (Category.id_comp (i)))
  exact Finite.of_equiv _ ((e.app G).symm.toLinearEquiv.toEquiv)

include nil unit in
/-- All compact direct images outside degree two vanish on the entire nil base. -/
theorem closedLineNilResidual_higher_off (d : ℕ) (off : d ≠ 2) :
    IsZero (((H (W) d)).obj ((pb (π S)).obj G)) := by
  have := reducedStalk_finite K S ε m G
  exact ((pb (g)).map_isZero (closedLineFiniteResidual_higher_off K m unit (G₀) d off)).of_iso
    (closedLineNilResidual_higherComparison K S ε nil m G d).symm

/-- The surviving top sheaf is the original parameter sheaf on the thick base. -/
@[no_expose] def closedLineNilResidual_higher_top :
    ((H (W) 2)).obj ((pb (π S)).obj G) ≅ G := by
  have := reducedStalk_finite K S ε m G
  exact (closedLineNilResidual_higherComparison K S ε nil m G 2).symm ≪≫
    (pb (g)).mapIso (closedLineFiniteResidual_higher_top K m unit (G₀)) ≪≫ closedLineNilResidual_recover K S ε nil m G

/-- The bounded-below closed-line integral over any split nil thickening is
the original finite-stalk residual sheaf in degree two. -/
@[no_expose] def closedLineNilResidual_compactShift :
    (chartCompactImage (W) (ZMod m)).obj ((pb (π S)).obj G) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (B S).smallEtaleTopology M) 2).obj G :=
  boundedRightDerived_single (EtaleBaseChange.push (W).p (ZMod m)) _ 2
    (closedLineNilResidual_higher_top K S ε nil m unit G) (closedLineNilResidual_higher_off K S ε nil m unit G)

section LocalArtin
variable [IsLocalRing S] [FiniteDimensional K S]

/-- Over any finite-dimensional local parameter algebra, a residual sheaf
with finite geometric stalks has the same compact two-degree shift. -/
@[no_expose] def closedLineLocalArtinResidual_compactShift
    (fin : ∀ s : B K ⟶ B S, Finite (((Scheme.pointSmallEtale s).sheafFiber (A := M)).obj G)) :
    (chartCompactImage (W) (ZMod m)).obj ((pb (π S)).obj G) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (B S).smallEtaleTopology M) 2).obj G := by
  let h := localArtin_nilAugmentation K S
  let ε' := h.choose
  have := fin (Spec.map (CommRingCat.ofHom ε'.toRingHom))
  exact closedLineNilResidual_compactShift K S ε' h.choose_spec m unit G
end LocalArtin

end DimensionGrowth.EndpointOrthogonality
