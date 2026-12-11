/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedThickeningBaseChange
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineEndpointFibres
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteDirectImageExact
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperExtensionByZero
public import StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CompositeRightDerivedFunctors

/-! Integration of finite parameter coefficients on the original base. The
finite map may ramify, be inseparable or be a closed immersion. Exact finite
direct image preserves every compact higher image and the original module
structure. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections CategoryTheory.Functor Stacks.Cohomology.CompositeRightDerived
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y A B : Scheme.{0}} {p : X ⟶ B} {q : Y ⟶ A} {s : A ⟶ B} {a : Y ⟶ X}
  [IsFinite s] [IsFinite a] (Λ : Type) [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ
local notation:max "pf" f:arg => EtaleBaseChange.push f Λ

/-- Commuting finite direct images through an arbitrary projection gives a
natural isomorphism of higher-image functors, in every degree. -/
@[no_expose] def finiteParameterHigherPush (w : a ≫ p = q ≫ s) (d : ℕ) :
    (pf a) ⋙ (pf p).rightDerived d ≅ (pf q).rightDerived d ⋙ (pf s) := by
  have := EtaleBaseChange.finite_push_exact s Λ
  have := EtaleBaseChange.finite_push_exact a Λ
  have : PreservesFiniteColimits (pf a) := Functor.preservesFiniteColimits_of_preservesHomology _
  have := EtaleNearbyCycles.pullback_finiteLimits (R := Λ) a
  have : (pf a).PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange a).sheafAdjunctionContinuous M X.smallEtaleTopology Y.smallEtaleTopology)
  let h := thickeningPushComp Λ q s (a ≫ p) w.symm ≪≫ (thickeningPushComp Λ a p (a ≫ p) rfl).symm
  exact (compRightDerivedNatIso (pf a) (pf p) d).symm ≪≫
    (EtaleBaseChange.exactPostcomp (pf q) (pf s) ((pf a) ⋙ (pf p)) h d).symm

variable {U V : Scheme.{0}} {u : U ⟶ B} {v : V ⟶ A}
  (C : TauCeti.Compactification u) (D : TauCeti.Compactification v)
  {g : D.Xbar ⟶ C.Xbar} [IsFinite g] {h : V ⟶ U}
  (sq : IsPullback h D.j C.j g) (over : g ≫ C.p = D.p ≫ s)
include sq over

/-- The coefficient on the original interior is the actual finite direct
image. Its extension by zero introduces no boundary terms. -/
@[no_expose] def finiteParameterCompactHigherPush (d : ℕ) :
    (pf h) ⋙ chartCompactHigherImage C Λ d ≅ chartCompactHigherImage D Λ d ⋙ (pf s) :=
  (Functor.associator ..).symm ≪≫ isoWhiskerRight (properDirectImageExtensionByZero sq) _ ≪≫
    Functor.associator .. ≪≫ isoWhiskerLeft _ (finiteParameterHigherPush Λ over d) ≪≫ (Functor.associator ..).symm

/-- A compact image supported in a single degree stays concentrated after
finite parameter direct image, with the entire top module sheaf retained. -/
@[no_expose] def finiteParameterCompactShift (F : Sheaf V.smallEtaleTopology M)
    (G : Sheaf A.smallEtaleTopology M) (n : ℕ) (top : (chartCompactHigherImage D Λ n).obj F ≅ G)
    (off : ∀ d, d ≠ n → IsZero ((chartCompactHigherImage D Λ d).obj F)) :
    (chartCompactImage C Λ).obj ((pf h).obj F) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf B.smallEtaleTopology M) n).obj ((pf s).obj G) :=
  boundedRightDerived_single (pf C.p) _ n
    ((finiteParameterCompactHigherPush Λ C D sq over n).app F ≪≫ (pf s).mapIso top)
    (fun d hd ↦ ((pf s).map_isZero (off d hd)).of_iso ((finiteParameterCompactHigherPush Λ C D sq over d).app F))

/-- The unit-pivot branch also remains zero on the ambient parameter space. -/
theorem finiteParameterCompact_isZero (F : Sheaf V.smallEtaleTopology M)
    (van : ∀ d, IsZero ((chartCompactHigherImage D Λ d).obj F)) :
    IsZero ((chartCompactImage C Λ).obj ((pf h).obj F)) :=
  compactBoundedImage_isZero C.p _ fun d ↦ ((pf s).map_isZero (van d)).of_iso
    ((finiteParameterCompactHigherPush Λ C D sq over d).app F)

end DimensionGrowth.EndpointOrthogonality
