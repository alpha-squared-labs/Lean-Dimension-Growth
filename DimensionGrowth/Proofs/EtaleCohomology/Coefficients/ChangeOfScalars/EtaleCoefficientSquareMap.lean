/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientSquare
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleSemilinearBaseChange

/-! The explicit extension on section modules agrees with the adjunction
on sheaves. A base-change isomorphism therefore remains a base-change
isomorphism after extension on both sides of a coefficient square. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped ChangeOfRings TensorProduct
namespace DimensionGrowth.EtaleLinearHom
variable {S : Scheme.{0}} {R L : Type} [CommRing R] [CommRing L] (h : R →+* L)
  {F : Sheaf S.smallEtaleTopology (ModuleCat.{0} R)} {N : Sheaf S.smallEtaleTopology (ModuleCat.{0} L)}

theorem coeffAdj_extendSheafMap (v : F ⟶ (restrictCoeff S h).obj N) :
    (coeffAdj S h).homEquiv _ _ (extendSheafMap h v) = v := by
  rw [Adjunction.homEquiv_unit]
  apply Sheaf.hom_ext
  change ((coeffAdj S h).unit.app F).hom ≫ _ = v.hom
  rw [Sheaf.adjunction_unit_app_hom]
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (ConcreteCategory.congr_hom (congr_app (extendSheafMap_unit h v) U)
    ((1:L) ⊗ₜ[R,h] x)).trans (extendModuleMap_one h (v.hom.app U) x)

variable {R' T T' : Type} [CommRing R'] [CommRing T] [CommRing T']
  (r : R →+* R') (i : R →+* T) (j : R' →+* T') (s : T →+* T') (sq : s.comp i = j.comp r)
  {F' : Sheaf S.smallEtaleTopology (ModuleCat.{0} R')} (e : (extendCoeff S r).obj F ≅ F')

instance squareSemilinearMap_isIso : IsIso (extendSheafMap s (squareSemilinearMap r i j s sq e)) := by
  let v := squareSemilinearMap r i j s sq e
  have eq : extendSheafMap s v = ((coeffAdj S s).homEquiv _ _).symm v :=
    ((coeffAdj S s).homEquiv _ _).eq_symm_apply.mpr (coeffAdj_extendSheafMap s v)
  rw [eq]
  exact squareSemilinearMap_adjoint_isIso r i j s sq e

variable (Φ : GrothendieckTopology.Point.{0} S.smallEtaleTopology)

theorem squareSemilinearMap_stalk_unit (x : ↑(Φ.sheafFiber.obj F)) :
    semilinearStalkMap s (squareSemilinearMap r i j s sq e) Φ
        (semilinearStalkMap i ((coeffAdj S i).unit.app F) Φ x) =
      semilinearStalkMap j ((coeffAdj S j).unit.app F') Φ
        (semilinearStalkMap r ((coeffAdj S r).homEquiv _ _ e.hom) Φ x) := by
  obtain ⟨U,y,v,rfl⟩ := Φ.toPresheafFiber_jointly_surjective (P := F.obj) x
  let p := (coeffAdj S i).unit.app F
  let q := (coeffAdj S r).homEquiv _ _ e.hom
  let a := squareSemilinearMap r i j s sq e
  let b := (coeffAdj S j).unit.app F'
  exact (congrArg (fun z ↦ semilinearStalkMap s a Φ z) (semilinearStalkMap_germ i p Φ y v)).trans
    ((semilinearStalkMap_germ s a Φ y (p.hom.app (op U) v)).trans
      ((congrArg (fun z ↦ Φ.toPresheafFiber U y ((extendCoeff S j).obj F').obj z)
        (squareSemilinearMap_unit r i j s sq e (op U) v)).trans
        ((semilinearStalkMap_germ j b Φ y (q.hom.app (op U) v)).symm.trans
          (congrArg (fun z ↦ semilinearStalkMap j b Φ z) (semilinearStalkMap_germ r q Φ y v).symm))))

variable (R L) [Algebra R L]

/-- The unit of scalar extension on geometric stalks is the map to elementary
tensors, including for nonflat quotient coefficient changes. -/
theorem tensorStalk_unit (x : ↑(Φ.sheafFiber.obj F)) :
    tensorStalk R L F Φ (semilinearStalkMap (algebraMap R L) ((coeffAdj S (algebraMap R L)).unit.app F) Φ x)
      = (1:L) ⊗ₜ[R] x := by
  let f := algebraMap R L
  let a := (coeffAdj S f).unit.app F
  let c := extendScalarsStalk f F Φ
  let v := semilinearStalkMap f a Φ
  have adjId : extendSheafMap f a = 𝟙 _ := by
    apply ((coeffAdj S f).homEquiv _ _).injective
    rw [coeffAdj_extendSheafMap,Adjunction.homEquiv_unit,(restrictCoeff S f).map_id]
    exact (Category.comp_id a).symm
  have pair := extendSheafMap_stalk f a Φ
  rw [adjId, Φ.sheafFiber.map_id] at pair
  have hc : c.inv = extendModuleMap f v := by
    apply (cancel_epi c.hom).mp
    exact (Iso.hom_inv_id c).trans pair.symm
  have hx : c.inv ((1:L) ⊗ₜ[R,f] x) = v x :=
    (ConcreteCategory.congr_hom hc _).trans (extendModuleMap_one f v x)
  change extendScalarsTensor R L _ (c.hom (v x)) = _
  rw [← hx]
  exact (congrArg (extendScalarsTensor R L _) (c.toLinearEquiv.apply_symm_apply _)).trans
    (extendScalarsTensor_tmul R L _ 1 x)

end DimensionGrowth.EtaleLinearHom
