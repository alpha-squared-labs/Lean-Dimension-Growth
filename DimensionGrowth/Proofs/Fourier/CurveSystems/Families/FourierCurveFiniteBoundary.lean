/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePencilBoundaryLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientEpimorphisms

/-! The extension-by-zero counit for arbitrary module sheaves, across a finite
boundary on a geometric variety. In degrees at least two any extension on
the ambient scheme computes the compact cohomology of its restriction. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K R : Type} [Field K] [IsAlgClosed K] [CommRing R] {U X : Scheme.{0}}
    (j : U ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f]
set_option quotPrecheck false
local notation "M" => ModuleCat.{0} R
local notation "A" => sheafCompose X.smallEtaleTopology (forget₂ M AddCommGrpCat.{0})
local notation "res" => (openSite j).sheafPushforwardContinuous M U.smallEtaleTopology X.smallEtaleTopology
include f in
/-- Only the support outside the open has to be finite. The ambient
compactification may have additional components on which the sheaf is zero. -/
def finiteSupport_compactModuleEquiv (F : Sheaf X.smallEtaleTopology M)
    (Z : Set X) [Finite Z] (pointClosed : ∀ x : Z, IsClosed {(x : X)})
    (outside : ∀ x : X, x ∉ Set.range j → x ∉ Z →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj F)) (d : ℕ) :
    compactCohomology j ((res).obj F) (d+2) ≃+ Sheaf.H.{0} ((A).obj F) (d+2) := by
  classical
  let p (x : Z) := pointOfClosedPoint f x.1 (pointClosed x)
  have inst (x : Z) : IsClosedImmersion (p x) :=
    isClosedImmersion_of_comp_eq_id f _ (pointOfClosedPoint_comp f x.1 (pointClosed x))
  have distinct : Function.Injective (fun i : Z ↦ p i default) := fun a b eq ↦
    Subtype.ext (by simpa [p] using eq)
  let L := openLocalization j F
  let Q := (A).obj L.X₃
  have supported (x : X) (hx : ∀ i : Z, x ≠ p i default) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj Q) := by
    let Φ := Scheme.pointSmallEtale (geometricPoint x)
    have z : IsZero (Φ.sheafFiber.obj L.X₃) := by
      by_cases interior : x ∈ Set.range j
      · exact openLocalization_zero_on_open j (geometricPoint x) F (by simpa using interior)
      · have notZ : x ∉ Z := fun mem ↦ hx ⟨x,mem⟩ (pointOfClosedPoint_apply ..).symm
        have iso := openLocalization_boundary_isIso j (geometricPoint x) F (by simpa using interior)
        exact (outside x interior notZ).of_iso (asIso (Φ.sheafFiber.map L.g)).symm
    exact ((forget₂ M AddCommGrpCat.{0}).map_isZero z).of_iso
      ((Φ.sheafFiberCompIso (forget₂ M AddCommGrpCat.{0})).app L.X₃)
  have := punctureGerms_isIso p Q distinct supported
  have seq := EtaleLinearHom.shortExact_underlyingAbelian L (openLocalization_shortExact j F)
  exact AddEquiv.ofBijective (Sheaf.H.map ((A).map L.f) (d+2))
    (cohomology_bijective_of_punctureQuotient (fun i ↦ Scheme.pointSmallEtale (p i))
      (fun i ↦ (Scheme.pointSmallEtale (p i)).sheafFiber.obj Q) seq (asIso (punctureGerms p Q)) d)

include f in
/-- The canonical map, with the actual coefficient sheaf, induces an
isomorphism without any constant or lisse condition at the removed points. -/
def cofiniteOpen_compactModuleEquiv [Finite {x : X // x ∉ Set.range j}] (F : Sheaf X.smallEtaleTopology M) (d : ℕ) :
    compactCohomology j ((res).obj F) (d+2) ≃+ Sheaf.H.{0} ((A).obj F) (d+2) := by
  classical
  let Z : Set X := (Set.range j)ᶜ
  have closed : IsClosed Z := j.isOpenEmbedding.isOpen_range.isClosed_compl
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : JacobsonSpace Z := JacobsonSpace.of_isClosedEmbedding closed.isClosedEmbedding_subtypeVal
  have : Finite Z := inferInstanceAs (Finite {x : X // x ∉ Set.range j})
  have pointClosed (x : Z) : IsClosed {(x : X)} := by
    simpa only [Set.image_singleton] using closed.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton (x := x))
  exact finiteSupport_compactModuleEquiv j f F Z pointClosed (fun x out nz ↦ (nz out).elim) d

end DimensionGrowth.EtaleCompactSections
