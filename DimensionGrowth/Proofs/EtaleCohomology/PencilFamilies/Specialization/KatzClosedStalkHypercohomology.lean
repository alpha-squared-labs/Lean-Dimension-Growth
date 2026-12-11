/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleSpecialFibreHypercohomology
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzGeometricTraitFibre
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperBaseChangeFibre

/-! The stalk of the original pencil at a geometric parameter maps to the
source of the specialization on its completed trait. This is the closed
side of the proper-base-change comparison in Katz, Theorem 13. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DerivedCategory
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleNearbyCycles EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard HasExt.standard
variable {k Ω R : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [CommRing R]
  {Y : Scheme.{0}} (π : Y ⟶ Spec (.of (_root_.Polynomial k))) (t : Ω)
local notation "M" => ModuleCat.{0} R
local notation "t₀" => pencilFieldParameter (k := k) t
local notation "Z" => pullback π (t₀)
local notation "traitProjection" => pullback.fst π (trait (k := k) t)
local notation "specialMember" => traitSpecialMember π t
local notation "originalMember" => pullback.fst π (t₀)
local notation "D" => Sheaf (Z).smallEtaleTopology M
local notation "Λ" => (constantSheaf (Z).smallEtaleTopology M).obj (ModuleCat.of R R)
local notation "coef" => arithmeticPullback (traitProjection) M ⋙ arithmeticPullback (specialMember) M
local notation "Γₘ" => (sheafSections (Z).smallEtaleTopology M).obj (op (baseObject (Z)))

/-- The coefficient restriction to the closed member is independent of whether
one first pulls the original pencil back to the completed trait. -/
private def closedCoefficientIso : arithmeticPullback (originalMember) M ≅ (coef) :=
  eqToIso (congrArg (fun a ↦ arithmeticPullback a M) (show (originalMember) = (specialMember) ≫ (traitProjection) by
    simp [traitSpecialMember])) ≪≫ arithmeticPullbackComp M (specialMember) (traitProjection)

variable (q : ℕ)
local notation "target" G:arg => ((singleFunctor D (q:ℤ)).obj Λ ⟶
  Q.obj ((CochainComplex.singleFunctor D 0).obj ((coef).obj G)))
local notation "stalks" => (push π R).rightDerived q ⋙ (Scheme.pointSmallEtale (t₀)).sheafFiber


private def closedStalkToSectionsNat :
    (stalks) ⟶ (coef) ⋙ (Γₘ).rightDerived q :=
  stalkToFibreNat π (t₀) q ≫ Functor.whiskerRight (closedCoefficientIso (R := R) π t).hom ((Γₘ).rightDerived q)

/-- The ordinary stalk-to-fibre map, with its target identified with the
actual hypercohomology source of the completed-pencil specialization. -/
def closedStalkToSpecializationSource (F : Sheaf Y.smallEtaleTopology (ModuleCat.{0} R)) : (stalks).obj F →+ (target F) :=
  (specialFibreHypercohomology (Z) q ((coef).obj F)).symm.toAddMonoidHom.comp
    ((closedStalkToSectionsNat (R := R) π t q).app F).hom.toAddMonoidHom

/-- At a proper-base-change isomorphism the comparison is a bijection. -/
theorem closedStalkToSpecializationSource_bijective (F : Sheaf Y.smallEtaleTopology (ModuleCat.{0} R)) (comparison : IsIso (stalkToFibre π F (t₀) q)) :
    Function.Bijective (closedStalkToSpecializationSource π t q F) := by
  let c := ((Γₘ).rightDerived q).mapIso ((closedCoefficientIso (R := R) π t).app F)
  exact (specialFibreHypercohomology (Z) q ((coef).obj F)).symm.bijective.comp
    (c.toLinearEquiv.bijective.comp ((ConcreteCategory.isIso_iff_bijective _).mp comparison))

/-- The comparison commutes with every change of the original coefficient
sheaf, hence in particular with reduction between successive finite levels. -/
theorem closedStalkToSpecializationSource_natural {F F' : Sheaf Y.smallEtaleTopology M} (c : F ⟶ F') (x : (stalks).obj F) :
    closedStalkToSpecializationSource π t q F' ((stalks).map c x) =
      closedStalkToSpecializationSource π t q F x ≫ (singleFunctor D 0).map ((coef).map c) := by
  let e := specialFibreHypercohomology (Z) q ((coef).obj F)
  let e' := specialFibreHypercohomology (Z) q ((coef).obj F')
  let b := closedStalkToSectionsNat (R := R) π t q
  apply e'.injective
  rw [show e' (closedStalkToSpecializationSource π t q F' ((stalks).map c x)) = _ from e'.apply_symm_apply _]
  rw [specialFibreHypercohomology_natural]
  change b.app F' ((stalks).map c x) = ((Γₘ).rightDerived q).map ((coef).map c) (e (e.symm _))
  rw [e.apply_symm_apply]
  exact ConcreteCategory.congr_hom (b.naturality c) x

end DimensionGrowth.Katz.ProjectivePencil
