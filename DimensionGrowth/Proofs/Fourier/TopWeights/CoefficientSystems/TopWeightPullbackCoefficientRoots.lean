/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightIrreducibleCurvePurity
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementBaseChange
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DeligneConclusionsPow

/-! Coefficient roots under a map of arithmetic schemes with arbitrary
geometric base point and path. The exponent is the relative residue degree. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Stacks.Frobenius Matrix
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k L : Type} [Field k] [Fintype k] [Field L] [Fintype L] {X C : Scheme.{0}}
    [ConnectedSpace X] [ConnectedSpace C] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    (c : C ⟶ Spec (.of L)) [LocallyOfFiniteType c] (g : C ⟶ X)
    (x : GeometricPoint X) (y : GeometricPoint C)
    (P : finiteEtaleFiberFunctor (y.map g) ≅ finiteEtaleFiberFunctor x)
local notation "pull" => (etaleFundamentalGroupMulEquiv P).toMonoidHom.comp (etaleFundamentalGroupMap g y).toMonoidHom

omit [ConnectedSpace C] in
private theorem geometricFrobenius_changeBasepoint (v : closedPoints X) :
    ∃ h : EtaleFundamentalGroup X x,
      etaleFundamentalGroupMulEquiv P (geometricFrobeniusFamily f (y.map g) v) =
        h * geometricFrobeniusFamily f x v * h⁻¹ := by
  have := finite_residueField f v.val v.property
  let s := (nonempty_finiteEtaleFiberFunctorIso X (geometricPointAt X v.val) (y.map g)).some
  let t := (nonempty_finiteEtaleFiberFunctorIso X (geometricPointAt X v.val) x).some
  let h : EtaleFundamentalGroup X x := Aut.of (t.symm ≪≫ s ≪≫ P)
  have hp : s ≪≫ P = t ≪≫ h.asIso := by
    change s ≪≫ P = t ≪≫ t.symm ≪≫ s ≪≫ P
    rw [Iso.self_symm_id_assoc]
  let a := (frobeniusDataOfPath x v t).localElement
  have eq : etaleFundamentalGroupMulEquiv P (etaleFundamentalGroupMulEquiv s a) =
      h * etaleFundamentalGroupMulEquiv t a * h⁻¹ := by
    rw [← etaleFundamentalGroupMulEquiv_trans,hp]
    exact FrobeniusData.element_path_trans (frobeniusDataOfPath x v t) h
  refine ⟨h,?_⟩
  change etaleFundamentalGroupMulEquiv P (etaleFundamentalGroupMulEquiv s a)⁻¹ =
    h * (etaleFundamentalGroupMulEquiv t a)⁻¹ * h⁻¹
  rw [map_inv,eq,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,mul_assoc]

/-- The full characteristic polynomial is preserved under change of base
point and passage to the appropriate power of the original Frobenius. -/
theorem coefficientCharpoly_pullback_pow {E : Type} [Field E] {r : ℕ}
    (σ : EtaleFundamentalGroup X x →* GL (Fin r) E)
    (u : closedPoints C) (closed : g.base u.val ∈ closedPoints X) :
    ((σ.comp (pull)) (geometricFrobeniusFamily c y u)).val.charpoly =
      ((σ (geometricFrobeniusFamily f x ⟨g.base u.val,closed⟩)).val ^ residueFieldMapDegree g u).charpoly := by
  have := finite_residueField c u.val u.property
  have := finite_residueField f (g.base u.val) closed
  obtain ⟨a,ha⟩ := exists_etaleFundamentalGroupMap_geometricFrobeniusFamily_eq_conj_pow g y u closed f c
  obtain ⟨b,hb⟩ := geometricFrobenius_changeBasepoint f g x y P ⟨g.base u.val,closed⟩
  let T := etaleFundamentalGroupMulEquiv P
  have hfr : T (etaleFundamentalGroupMap g y (geometricFrobeniusFamily c y u)) =
      (T a * b) * geometricFrobeniusFamily f x ⟨g.base u.val,closed⟩ ^ residueFieldMapDegree g u * (T a * b)⁻¹ := by
    rw [ha,map_mul,map_mul,map_inv,map_pow,hb,conj_pow,_root_.mul_inv_rev]
    group
  change (σ (T (etaleFundamentalGroupMap g y _))).val.charpoly = _
  rw [hfr,map_mul,map_mul,map_inv,charpoly_conj_val,map_pow,Units.val_pow_eq_pow_val]

/-- Each original root at the image point gives its residue-degree
power in the stalk of the actual restricted representation. -/
theorem coefficientRoot_pullback_pow {E : Type} [Field E] {r : ℕ}
    (σ : EtaleFundamentalGroup X x →* GL (Fin r) E) (θ : E →+* ℂ)
    (u : closedPoints C) (closed : g.base u.val ∈ closedPoints X)
    (z : ℂ) (hz : ((σ (geometricFrobeniusFamily f x ⟨g.base u.val,closed⟩)).val.charpoly.map θ).IsRoot z) :
    (((σ.comp (pull)) (geometricFrobeniusFamily c y u)).val.charpoly.map θ).IsRoot
      (z ^ residueFieldMapDegree g u) := by
  rw [coefficientCharpoly_pullback_pow f c g x y P σ u closed,←Matrix.charpoly_mulVecLin,Matrix.mulVecLin_pow]
  apply isRoot_charpoly_map_pow
  rwa [Matrix.charpoly_mulVecLin]

omit [ConnectedSpace X] [LocallyOfFiniteType f] [Fintype k] in
private theorem residueFieldCard (v : X) [Finite (X.residueField v)] :
    Nat.card (X.residueField v) = Nat.card k ^ residueDegree f v := by
  let := (fieldToResidue f v).hom.toAlgebra
  have : Module.Finite k (X.residueField v) := Module.Finite.of_finite
  exact Module.natCard_eq_pow_finrank

omit [ConnectedSpace X] [ConnectedSpace C] in
/-- The residue-field exponent times the degree downstairs equals the
ground field extension degree times the closed-point degree upstairs. -/
theorem residueDegree_pullback_mul [Algebra k L] (u : closedPoints C) (closed : g.base u.val ∈ closedPoints X) :
    residueDegree f (g.base u.val) * residueFieldMapDegree g u = Module.finrank k L * residueDegree c u.val := by
  have := finite_residueField c u.val u.property
  have := finite_residueField f (g.base u.val) closed
  let := (g.residueFieldMap u.val).hom.toAlgebra
  have : Module.Finite (X.residueField (g.base u.val)) (C.residueField u.val) := Module.Finite.of_finite
  have : Module.Finite k L := Module.Finite.of_finite
  have size : 2 ≤ Nat.card k := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card (α:=k)
  apply Nat.pow_right_injective size
  dsimp only
  rw [pow_mul,pow_mul,←residueFieldCard f,
    ←Module.natCard_eq_pow_finrank (K:=k) (V:=L),←residueFieldCard c]
  exact (Module.natCard_eq_pow_finrank (K:=X.residueField (g.base u.val)) (V:=C.residueField u.val)).symm

end DimensionGrowth
