/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientExtensionStalk
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! A commutative square of coefficient homomorphisms for étale module
sheaves. Extension along either side gives canonically isomorphic sheaves,
and the identification preserves the sections induced by the original
sheaf. This includes both the quotient and the base ring extension. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleLinearHom

variable (S : Scheme.{0}) {R R' T T' : Type} [CommRing R] [CommRing R'] [CommRing T] [CommRing T']

abbrev extendCoeff {D C : Type} [CommRing D] [CommRing C] (f : D →+* C) :=
  Sheaf.composeAndSheafify S.smallEtaleTopology (ModuleCat.extendScalars.{0,0,0} f)

abbrev restrictCoeff {D C : Type} [CommRing D] [CommRing C] (f : D →+* C) :=
  sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars.{0} f)

abbrev coeffAdj {D C : Type} [CommRing D] [CommRing C] (f : D →+* C) :
    extendCoeff S f ⊣ restrictCoeff S f :=
  Sheaf.adjunction S.smallEtaleTopology (ModuleCat.extendRestrictScalarsAdj.{0,0,0} f)

variable (r : R →+* R') (i : R →+* T) (j : R' →+* T') (s : T →+* T') (square : s.comp i = j.comp r)

def restrictSquareIso : restrictCoeff S j ⋙ restrictCoeff S r ≅ restrictCoeff S s ⋙ restrictCoeff S i := by
  let iso := (ModuleCat.restrictScalarsComp'.{0} r j (s.comp i) square).symm ≪≫ ModuleCat.restrictScalarsComp.{0} i s
  refine NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ (NatIso.ofComponents
    (fun U ↦ iso.app (F.obj.obj U)) (fun f ↦ iso.hom.naturality (F.obj.map f)))) ?_
  intro F G f
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact iso.hom.naturality (f.hom.app U)

def extendSquareIso : extendCoeff S i ⋙ extendCoeff S s ≅ extendCoeff S r ⋙ extendCoeff S j :=
  ((coeffAdj S i).comp (coeffAdj S s)).leftAdjointUniq
    (((coeffAdj S r).comp (coeffAdj S j)).ofNatIsoRight (restrictSquareIso S r i j s square))

variable {S} {F : Sheaf S.smallEtaleTopology (ModuleCat.{0} R)}
  {F' : Sheaf S.smallEtaleTopology (ModuleCat.{0} R')}
  (e : (extendCoeff S r).obj F ≅ F')

/-- Extend the semilinear transition on its source and target along the
horizontal coefficient maps. Its adjoint over the new ring is itself an
isomorphism. -/
def squareSemilinearMap :
    (extendCoeff S i).obj F ⟶ (restrictCoeff S s).obj ((extendCoeff S j).obj F') :=
  (coeffAdj S s).homEquiv _ _
    ((extendSquareIso S r i j s square).hom.app F ≫ (extendCoeff S j).map e.hom)

theorem squareSemilinearMap_adjoint :
    ((coeffAdj S s).homEquiv _ _).symm (squareSemilinearMap r i j s square e) =
      (extendSquareIso S r i j s square).hom.app F ≫ (extendCoeff S j).map e.hom :=
  ((coeffAdj S s).homEquiv _ _).symm_apply_apply _

theorem squareSemilinearMap_adjoint_isIso :
    IsIso (((coeffAdj S s).homEquiv _ _).symm (squareSemilinearMap r i j s square e)) := by
  rw [squareSemilinearMap_adjoint]
  infer_instance

/-- The semilinear transition sends the coefficient-unit image of every
original section to the coefficient-unit image of its original reduction. -/
theorem squareSemilinearMap_unit (U : S.Etaleᵒᵖ) (x : F.obj.obj U) :
    (squareSemilinearMap r i j s square e).hom.app U (((coeffAdj S i).unit.app F).hom.app U x) =
      ((coeffAdj S j).unit.app F').hom.app U (((coeffAdj S r).homEquiv _ _ e.hom).hom.app U x) := by
  let a := (coeffAdj S i).comp (coeffAdj S s)
  let b := ((coeffAdj S r).comp (coeffAdj S j)).ofNatIsoRight (restrictSquareIso S r i j s square)
  let w := (extendSquareIso S r i j s square).hom.app F
  let z := ((coeffAdj S r).unit.app F).hom.app U x
  have h := congrArg (fun q : F ⟶ _ ↦ q.hom.app U x) (a.unit_leftAdjointUniq_hom_app b F)
  have hz := congrArg (fun q : (extendCoeff S r).obj F ⟶ _ ↦ q.hom.app U z)
    ((coeffAdj S j).unit.naturality e.hom)
  change w.hom.app U (((coeffAdj S s).unit.app _).hom.app U (((coeffAdj S i).unit.app F).hom.app U x)) =
    ((coeffAdj S j).unit.app _).hom.app U z at h
  change ((extendCoeff S j).map e.hom).hom.app U
    (w.hom.app U (((coeffAdj S s).unit.app _).hom.app U (((coeffAdj S i).unit.app F).hom.app U x))) =
    ((coeffAdj S j).unit.app F').hom.app U (e.hom.hom.app U z)
  exact (congrArg (fun y ↦ ((extendCoeff S j).map e.hom).hom.app U y) h).trans hz.symm

end DimensionGrowth.EtaleLinearHom
