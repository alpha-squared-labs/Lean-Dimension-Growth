/-
The finite-support argument follows the Tau Ceti contributors,
WeilDivisor/Scheme/Principal, revision 76161b5b, copyright 2026,
licensed under Apache 2.0.
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierWeilDegree
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Degree

/-! Ordinary orders of rational functions, their finite divisor, and the
comparison between residue-weighted degree and the closed-point degree on a
geometric curve. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open TauCeti.AlgebraicGeometry (WeilDivisor SchemeWeilDivisor CodimensionOnePoint)
namespace DimensionGrowth.EtaleCompactSections

variable {C : Scheme.{0}} [IsIntegral C]

/-- Closed points and codimension-one points on an integral curve of dimension one. -/
def curveClosedEquivCodimensionOne (dim : topologicalKrullDim C = 1) :
    closedPoints C ≃ CodimensionOnePoint C where
  toFun x := ⟨x.val, by
    apply le_antisymm
    · exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim x.val).trans_eq dim
    · rw [Order.one_le_iff_pos,Order.coheight_pos]
      intro max
      exact closedPoint_ne_curveGeneric x dim
        (Specializes.antisymm (max (genericPoint_specializes x.val))
          (genericPoint_specializes x.val)).eq⟩
  invFun x := ⟨x.val, TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
    (fun y ↦ by exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim y).trans_eq dim) x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

section Order
variable (C) [IsNoetherian C]

/-- Mathlib's order on units of the function field, with the finite-support
condition proved on the underlying scheme. -/
def ordinaryCurveOrderSystem :
    WeilDivisor.OrderSystem (CodimensionOnePoint C) (Additive C.functionFieldˣ) where
  ord x :=
    { toFun := fun a ↦ C.ord a.toMul.val x.val
      map_zero' := congrFun C.ord_one x.val
      map_add' a b := C.ord_mul a.toMul.ne_zero b.toMul.ne_zero }
  finite_support a := by
    obtain ⟨U,_,b,hU,hb,hu⟩ := exists_isUnit_germ_eq C a.toMul.val a.toMul.ne_zero
    let : Nonempty U := hU
    refine (TauCeti.AlgebraicGeometry.CodimensionOnePoint.finite_setOfPred_notMem U).subset ?_
    intro x hx hxU
    apply hx
    change C.ord a.toMul.val x.val = 0
    rw [← hb]
    exact C.ord_of_isUnit hu hxU

/-- The coordinate in the ordinary divisor is the same normalized integer
order used on the Zariski DVR in the étale Cartier construction. -/
theorem ordinaryCurveOrder_eq_cartierLocalOrder (x : CodimensionOnePoint C)
    [IsDiscreteValuationRing (C.presheaf.stalk x.val)] (a : Additive C.functionFieldˣ) :
    WeilDivisor.coeff ((ordinaryCurveOrderSystem C).principalDivisor a) x =
      cartierLocalOrder (C.presheaf.stalk x.val) C.functionField a := by
  rw [WeilDivisor.OrderSystem.coeff_principalDivisor]
  change C.ord a.toMul.val x.val = _
  rw [C.ord_eq_unzero_ordHom x.property a.toMul.ne_zero,WithZero.toAdd_unzero_eq_log]
  rfl

/-- Principal divisors as actual finite cycles on the closed points. -/
def ordinaryClosedPrincipalDivisor (dim : topologicalKrullDim C = 1) :
    Additive C.functionFieldˣ →+ WeilDivisor (closedPoints C) :=
  (Finsupp.domCongr (curveClosedEquivCodimensionOne dim).symm).toAddMonoidHom.comp
    (ordinaryCurveOrderSystem C).principalHom

theorem ordinaryClosedPrincipalDivisor_coeff (dim : topologicalKrullDim C = 1)
    (a : Additive C.functionFieldˣ) (x : closedPoints C) :
    WeilDivisor.coeff (ordinaryClosedPrincipalDivisor C dim a) x = C.ord a.toMul.val x.val := by
  simp only [ordinaryClosedPrincipalDivisor,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
    WeilDivisor.OrderSystem.principalHom_apply,WeilDivisor.coeff,Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply,Equiv.symm_symm]
  exact WeilDivisor.OrderSystem.coeff_principalDivisor _ _ _

end Order

variable {k : Type} [Field k] [IsAlgClosed k] (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f]

omit [IsIntegral C] in
/-- A closed point on a locally finite type scheme over an algebraically closed
field has residue degree one. -/
theorem geometricCurveClosed_residueDegree (x : closedPoints C) : f.residueDegree x.val = 1 := by
  let p := pointOfClosedPoint f x.val x.property
  have comp : p ≫ f = 𝟙 _ := pointOfClosedPoint_comp f x.val x.property
  have h := Scheme.Hom.residueDegree_comp p f default
  rw [comp, Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks] at h
  have img : p default = x.val := pointOfClosedPoint_apply ..
  rw [img] at h
  exact Nat.eq_one_of_mul_eq_one_right h.symm

/-- The degree of the reindexed cycle is the residue-weighted scheme degree.
This identifies the right-hand side of the ordinary product formula over the
geometric base field. -/
theorem closedDegree_eq_relativeDegree (dim : topologicalKrullDim C = 1) (D : SchemeWeilDivisor C) :
    WeilDivisor.degree ((Finsupp.domCongr (curveClosedEquivCodimensionOne dim).symm) D) =
      TauCeti.AlgebraicGeometry.SchemeWeilDivisor.relativeDegree f D := by
  let e := (curveClosedEquivCodimensionOne dim).symm
  have eq : (WeilDivisor.degree.comp (Finsupp.domCongr e).toAddMonoidHom) =
      TauCeti.AlgebraicGeometry.SchemeWeilDivisor.relativeDegree f := by
    apply AddMonoidHom.ext
    intro d
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add,hx,hy]
    | single x n =>
      rw [WeilDivisor.single_eq_zsmul_ofPoint,map_zsmul,map_zsmul]
      congr 1
      change WeilDivisor.degree ((Finsupp.domCongr e) (WeilDivisor.ofPoint x)) = _
      rw [WeilDivisor.domCongr_ofPoint,WeilDivisor.degree_ofPoint,
        TauCeti.AlgebraicGeometry.SchemeWeilDivisor.relativeDegree_ofPoint]
      exact_mod_cast (geometricCurveClosed_residueDegree f (e x)).symm
  exact DFunLike.congr_fun eq D

/-- A residue-weighted product formula for the ordinary divisor implies
degree zero for every finite closed cycle with the corresponding Zariski
orders, including a divisor constructed on a different site. -/
theorem closedDegree_zero_of_ordinaryProductFormula [IsNoetherian C] (dim : topologicalKrullDim C = 1)
    (a : Additive C.functionFieldˣ) (D : WeilDivisor (closedPoints C))
    (orders : ∀ x : closedPoints C, WeilDivisor.coeff D x = C.ord a.toMul.val x.val)
    (formula : TauCeti.AlgebraicGeometry.SchemeWeilDivisor.relativeDegree f
      ((ordinaryCurveOrderSystem C).principalDivisor a) = 0) : WeilDivisor.degree D = 0 := by
  have h : D = ordinaryClosedPrincipalDivisor C dim a := by
    exact WeilDivisor.ext fun x ↦ (orders x).trans (ordinaryClosedPrincipalDivisor_coeff C dim a x).symm
  rw [h, ordinaryClosedPrincipalDivisor, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    WeilDivisor.OrderSystem.principalHom_apply, closedDegree_eq_relativeDegree f dim]
  exact formula

end DimensionGrowth.EtaleCompactSections
