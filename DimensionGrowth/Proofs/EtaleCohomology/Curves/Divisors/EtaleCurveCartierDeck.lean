/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleBinaryFirstLocalization
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveUnramifiedSquareClasses

/-! Pullback along an actual scheme automorphism on the Kummer and Cartier
sequences. A principal Cartier divisor pulls back to the divisor of the
function under the induced map of function fields. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} (a : X ≅ X)
local notation "Ab" => AddCommGrpCat.{0}
local notation "P" => isoRestriction a Ab
local notation "c" => isoRestrictionConstant a Ab (AddCommGrpCat.of (ULift.{0} ℤ))
local notation "Gm" => etaleUnits X

/-- Pullback on the actual étale Picard group using the literal unit
sheaf on the isomorphic test schemes. -/
def etaleUnitsDeckPullback (n : ℕ) : Sheaf.H.{0} Gm n →+ Sheaf.H.{0} Gm n :=
  Sheaf.H.pullback (P) (c) Gm n

variable [IsIntegral X]
local notation "S" => etaleCartierSequence X
local notation "ses" => etaleCartierSequence_shortExact X
local notation "cu" => cartierOpenGenericUnitsIso a.hom
local notation "cd" => etaleCartier_openIso a.hom
local notation "fieldOp" => (Units.map a.hom.functionFieldMap.hom.toMonoidHom).toAdditive

/-- The three genuine coefficient arrows from the pullback Cartier sequence. -/
def etaleCartierDeckComparison : (S).map (P) ⟶ S where
  τ₁ := 𝟙 _
  τ₂ := (cu).hom
  τ₃ := (cd).hom
  comm₁₂ := (Category.id_comp _).trans (cartierOpenUnits_square a.hom).symm
  comm₂₃ := (cartierOpenIso_π a.hom).symm

/-- Pullback of actual global Cartier divisors. -/
def etaleCartierDeckPullback : Sheaf.H.{0} (S).X₃ 0 →+ Sheaf.H.{0} (S).X₃ 0 :=
  (Sheaf.H.map (cd).hom 0).comp (Sheaf.H.pullback (P) (c) (S).X₃ 0)

/-- Pullback sends a Cartier divisor class to the class of its pullback. -/
theorem etaleUnitsDeckPullback_cartierClass (d : Sheaf.H.{0} (S).X₃ 0) :
    etaleUnitsDeckPullback a 1 (Sheaf.H.δ (ses) 0 1 rfl d) =
      Sheaf.H.δ (ses) 0 1 rfl (etaleCartierDeckPullback a d) := by
  have eq := Sheaf.H.map_pullback_δ (P) (c) (ses) (ses) (etaleCartierDeckComparison a) 0 1 rfl d
  exact (Sheaf.H.map_id_apply _).symm.trans eq

/-- The coefficient comparison on generic units is exactly the induced
function-field map, evaluated on the section over the terminal test object. -/
theorem etaleGenericUnitsDeckPullback_rational (u : Additive X.functionFieldˣ) :
    Sheaf.H.map (cu).hom 0 (Sheaf.H.pullback (P) (c) (S).X₂ 0 ((globalGenericUnits X).symm u)) =
      (globalGenericUnits X).symm (fieldOp u) := by
  let T := sectionTerminal X
  let V := baseObject X
  let read := Sheaf.H.equiv₀ (S).X₂ T
  have eval (z : Additive X.functionFieldˣ) : read ((globalGenericUnits X).symm z) = rationalEtaleUnitSection X z := by
    change read (read.symm _) = _
    exact read.apply_symm_apply _
  apply read.injective
  change Sheaf.H.equiv₀ _ T (Sheaf.H.map _ 0 _) = _
  rw [← Sheaf.H.equiv₀_naturality,isoRestrictionH0_section]
  rw [show Sheaf.H.equiv₀ (S).X₂ (sectionTerminal X) ((globalGenericUnits X).symm u) = _ from eval u,eval]
  change (cu).hom.hom.app (op V) ((S).X₂.obj.map (toBase ((openSite a.hom).obj V)).op
    (rationalEtaleUnitAt X V u)) = _
  rw [rationalEtaleUnitAt_restrict]
  exact cartierOpenGenericUnits_rational a.hom V u

/-- The divisor of a pulled-back function, before passing to either
the divisor-class group or the quotient by squares. -/
theorem etaleCartierDeckPullback_principal (u : Additive X.functionFieldˣ) :
    etaleCartierDeckPullback a (principalEtaleCartierDivisor X u) =
      principalEtaleCartierDivisor X (fieldOp u) := by
  let z := (globalGenericUnits X).symm u
  let w := Sheaf.H.pullback (P) (c) (S).X₂ 0 z
  change Sheaf.H.map (cd).hom 0 (Sheaf.H.pullback (P) (c) _ 0 (Sheaf.H.map (S).g 0 z)) = _
  rw [Sheaf.H.pullback_naturality]
  have sq := cartierOpenIso_π a.hom
  have eq := (Sheaf.H.map_comp_apply ((P).map (S).g) (cd).hom w).symm.trans
    ((congrArg (fun f ↦ Sheaf.H.map f 0 w) sq).trans (Sheaf.H.map_comp_apply (cu).hom (S).g w))
  exact eq.trans (congrArg (Sheaf.H.map (S).g 0) (etaleGenericUnitsDeckPullback_rational a u))

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2 : k)]
  (p : X ⟶ Spec (.of k)) [IsProper p]
local notation "F" => constantModTwoAbelian X
local notation "Kum" => smallKummerComplex X 2
local notation "rootsIso" => etaleModTwoRootsIso X (twoUnit_of_base p)

/-- The Kummer map of the actual binary cohomology intertwines positive
geometric pullback with pullback of the ordinary étale Picard class. -/
theorem binaryOrdinaryFirstPullback_kummer (x : binaryOrdinaryFirst X) :
    (properModTwoFirstPicardTorsion X p (binaryOrdinaryFirstUnderlying X (binaryOrdinaryFirstPullback a x))).val =
      etaleUnitsDeckPullback a 1 (properModTwoFirstPicardTorsion X p (binaryOrdinaryFirstUnderlying X x)).val := by
  let e := binaryOrdinaryFirstUnderlying X
  let b := (asIso (isoRestrictionConstant a Ab (AddCommGrpCat.of (ZMod 2)))).symm
  let z := Sheaf.H.pullback (P) (c) F 1 (e x)
  let i := (rootsIso).hom ≫ (Kum).f
  let root : (P).obj (etaleRoots X 2) ≅ etaleRoots X 2 := Iso.refl _
  let v := (P).mapIso (rootsIso) ≪≫ root ≪≫ (rootsIso).symm
  have hb : b.hom = v.hom := iso_hom_eq_of_mono_binaryConstant (𝟙 F) b v
  have coeff : b.hom ≫ i = (P).map i := by
    rw [hb,Functor.map_comp]
    simp only [v,Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc,i,root,
      Iso.refl_hom,Category.id_comp,Functor.mapIso_hom]
    apply congrArg (fun f ↦ (P).map (rootsIso).hom ≫ f)
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.hom_ext
    ext x
    exact (Scheme.muToGm_app_apply X 2 ((Scheme.Etale.forget X).obj U.unop) x).trans
      (Scheme.muToGm_app_apply X 2 ((Scheme.Etale.forget X).obj ((openSite a.hom).obj U.unop)) x).symm
  change Sheaf.H.map (Kum).f 1 (Sheaf.H.map (rootsIso).hom 1 (e (e.symm (Sheaf.H.map b.hom 1 z)))) =
    (etaleUnitsDeckPullback a 1) (Sheaf.H.map (Kum).f 1 (Sheaf.H.map (rootsIso).hom 1 (e x)))
  rw [e.apply_symm_apply]
  have gather (t : Sheaf.H.{0} F 1) := (Sheaf.H.map_comp_apply (rootsIso).hom (Kum).f t).symm
  refine (gather (Sheaf.H.map b.hom 1 z)).trans ?_
  apply Eq.trans _ (congrArg (etaleUnitsDeckPullback a 1) (gather (e x)).symm)
  exact (Sheaf.H.map_comp_apply b.hom i z).symm.trans ((congrArg (fun h ↦ Sheaf.H.map h 1 z) coeff).trans
    (Sheaf.H.pullback_naturality (P) (c) i (e x)).symm)

end DimensionGrowth.EtaleCompactSections
