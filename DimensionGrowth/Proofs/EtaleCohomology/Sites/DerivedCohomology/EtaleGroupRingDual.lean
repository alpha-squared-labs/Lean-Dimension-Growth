/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGroupRingDual
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleGlobalSectionGerms
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientExtensionStalk

/-! The geometric pairing of an ordinary-coefficient global functional
on a sheaf of modules over a finite abelian group ring. Recovering its
group-ring coefficients commutes with the action of the site point. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections
open ArtinSchreierTwist.FiniteCoefficients

variable {S : Scheme.{0}} {R G Ω : Type} [CommRing R] [CommGroup G] [Fintype G] [Field Ω] [IsSepClosed Ω]
  (F : Sheaf S.smallEtaleTopology (ModuleCat.{0} (MonoidAlgebra R G))) (p : Spec (.of Ω) ⟶ S)
local notation "Λ" => MonoidAlgebra R G
set_option quotPrecheck false in
local notation "D" => ModuleCat.restrictScalars.{0} (algebraMap R Λ)
local notation "Φ" => Scheme.pointSmallEtale p
set_option quotPrecheck false in
local notation "X" => ((Φ).sheafFiber (A := ModuleCat.{0} Λ)).obj F
set_option quotPrecheck false in
local notation "Y" => (D).obj (X)
local notation "N" => ModuleCat.of R R
local notation "F₀" => Functor.obj (sheafCompose S.smallEtaleTopology D) F
variable (a : (sheafCompose S.smallEtaleTopology (ModuleCat.restrictScalars.{0} (algebraMap R (MonoidAlgebra R G)))).obj F ⟶
  (constantSheaf S.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R))

/-- Take the ordinary stalk of a global map after restricting the
coefficient ring, and identify the source with the original stalk. -/
def scalarDualGerm : Y ⟶ N :=
  ((Φ).sheafFiberCompIso D).inv.app F ≫ (Φ).sheafFiber.map a ≫ (constantModuleGerm p N).hom

omit [Fintype G] in
theorem scalarDualGerm_add (b : F₀ ⟶ (constantSheaf S.smallEtaleTopology (ModuleCat.{0} R)).obj N)
    (v : ↑(X)) : scalarDualGerm F p (a+b) v = scalarDualGerm F p a v + scalarDualGerm F p b v := by
  let x := ((Φ).sheafFiberCompIso D).inv.app F v
  let c := (constantModuleGerm p N).hom
  change c ((Φ).sheafFiber.map (a+b) x) = c ((Φ).sheafFiber.map a x) + c ((Φ).sheafFiber.map b x)
  obtain ⟨U,y,s,hs⟩ := (Φ).toPresheafFiber_jointly_surjective (P := (F₀).obj) x
  rw [← hs]
  let germ := (Φ).toPresheafFiber U y ((constantSheaf S.smallEtaleTopology (ModuleCat.{0} R)).obj N).obj
  have natural (u : F₀ ⟶ (constantSheaf S.smallEtaleTopology (ModuleCat.{0} R)).obj N) :
      (Φ).sheafFiber.map u ((Φ).toPresheafFiber U y (F₀).obj s) = germ (u.hom.app (Opposite.op U) s) :=
    ConcreteCategory.congr_hom ((Φ).toPresheafFiber_naturality u.hom U y) s
  rw [natural, natural, natural]
  change c (germ (a.hom.app _ s + b.hom.app _ s)) = _
  rw [germ.hom.map_add]
  exact c.hom.map_add _ _

omit [Fintype G] in
theorem scalarDualGerm_zero (v : ↑(X)) : scalarDualGerm (R := R) (G := G) F p 0 v = 0 := by
  let x := ((Φ).sheafFiberCompIso D).inv.app F v
  let c := (constantModuleGerm p N).hom
  let z : F₀ ⟶ (constantSheaf S.smallEtaleTopology (ModuleCat.{0} R)).obj N := 0
  change c ((Φ).sheafFiber.map z x) = 0
  obtain ⟨U,y,s,hs⟩ := (Φ).toPresheafFiber_jointly_surjective (P := (F₀).obj) x
  rw [← hs]
  let germ := (Φ).toPresheafFiber U y ((constantSheaf S.smallEtaleTopology (ModuleCat.{0} R)).obj N).obj
  have natural : (Φ).sheafFiber.map z ((Φ).toPresheafFiber U y (F₀).obj s) = germ 0 :=
    ConcreteCategory.congr_hom ((Φ).toPresheafFiber_naturality z.hom U y) s
  rw [natural, germ.hom.map_zero]
  exact c.hom.map_zero

omit [Fintype G] in
theorem scalarDualGerm_precomp (h : F ⟶ F) (v : ↑(X)) :
    scalarDualGerm F p ((sheafCompose S.smallEtaleTopology D).map h ≫ a) v =
      scalarDualGerm F p a ((Φ).sheafFiber.map h v) := by
  let e := ((Φ).sheafFiberCompIso D).app F
  let c := (constantModuleGerm p N).hom
  change c ((Φ).sheafFiber.map (_ ≫ a) (e.inv v)) = c ((Φ).sheafFiber.map a (e.inv ((Φ).sheafFiber.map h v)))
  rw [Functor.map_comp]
  exact congrArg (fun w ↦ c ((Φ).sheafFiber.map a w)) (ConcreteCategory.congr_hom
    (((Φ).sheafFiberCompIso D).inv.naturality h).symm v)

omit [Fintype G] in
theorem moduleGerm_smul_identity (r : Λ) (x : ↑(X)) :
    (Φ).sheafFiber.map (r • 𝟙 F) x = r • x := by
  obtain ⟨U,y,s,rfl⟩ := (Φ).toPresheafFiber_jointly_surjective (P := F.obj) x
  have h := ConcreteCategory.congr_hom ((Φ).toPresheafFiber_naturality (r • 𝟙 F).hom U y) s
  exact h.trans (((Φ).toPresheafFiber U y F.obj).hom.map_smul r s)

omit [Fintype G] in
theorem scalarDualGerm_fixed (u : (Φ) ⟶ (Φ)) (v : ↑(X)) :
    scalarDualGerm F p a (u.sheafFiber.app F v) = scalarDualGerm F p a v := by
  let e := ((Φ).sheafFiberCompIso D).app F
  let x := e.inv v
  have natural := EtaleLinearHom.moduleFibreComp_pointMap D F.obj u
  have eq : e.hom (u.sheafFiber.app F₀ x) = (D).map (u.sheafFiber.app F) (e.hom x) :=
    ConcreteCategory.congr_hom natural x
  have compat : e.inv (u.sheafFiber.app F v) = u.sheafFiber.app F₀ x := by
    apply e.toLinearEquiv.injective
    exact (e.inv_hom_id_apply (u.sheafFiber.app F v)).trans
      ((congrArg (fun w ↦ (D).map (u.sheafFiber.app F) w) (e.inv_hom_id_apply v)).symm.trans eq.symm)
  let c := (constantModuleGerm p N).hom
  change c ((Φ).sheafFiber.map a (e.inv (u.sheafFiber.app F v))) = c ((Φ).sheafFiber.map a x)
  exact (congrArg (fun w ↦ c ((Φ).sheafFiber.map a w)) compat).trans
    (globalFunctionalGerm_fixed F₀ p a u x)

include a in
/-- The entire group-ring-valued linear form attached to an ordinary
global functional. All coefficients are determined by its translates. -/
def groupDualGerm : X ⟶ ModuleCat.of Λ Λ := by
  letI : Module R ↑(X) := Module.compHom ↑(X) (algebraMap R Λ)
  letI : IsScalarTower R Λ ↑(X) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let l : ↑(X) →ₗ[R] R := (scalarDualGerm F p a).hom
  exact ModuleCat.ofHom (groupValuedFunctional (R := R) (G := G) (M := ↑(X)) l)

theorem groupDualGerm_coeff (v : ↑(X)) (g : G) :
    (groupDualGerm F p a v).coeff g = scalarDualGerm F p a ((MonoidAlgebra.of R G g⁻¹) • v) := rfl

theorem groupDualGerm_fixed (u : (Φ) ⟶ (Φ)) (v : ↑(X)) :
    groupDualGerm F p a (u.sheafFiber.app F v) = groupDualGerm F p a v := by
  apply MonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro g
  exact (groupDualGerm_coeff F p a _ g).trans ((congrArg (scalarDualGerm F p a)
    (((u.sheafFiber.app F).hom.map_smul (MonoidAlgebra.of R G g⁻¹) v).symm)).trans
      ((scalarDualGerm_fixed F p a u _).trans (groupDualGerm_coeff F p a v g).symm))

end DimensionGrowth.EtaleCompactSections
