/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointBaseRays
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.FiniteProjectiveBaseSpecialization
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! A marked geometric base line is the kernel of a binary quotient.
The two charts Lᵢ(x) = 1 cover exactly its projective complement.
These charts detect both finiteness and nonemptiness at good primes. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] {f : ℕ}

@[expose] def exteriorChart (M : NormalForms k 4 f) (L : Vec k 4 →ₗ[k] Vec k 2) (i : Fin 2) :
    Set (Vec k 4) := {x | M.mapValue x=0 ∧ L x i=1}

private theorem chartPoints (M : NormalForms k 4 f) (L : Vec k 4 →ₗ[k] Vec k 2) :
    ((M.base \ linearPoints L.ker).Finite ∧ (M.base \ linearPoints L.ker).Nonempty) ↔
    (∀ i,(exteriorChart M L i).Finite) ∧ ∃ i,(exteriorChart M L i).Nonempty := by
  classical
  let B := M.base \ linearPoints L.ker
  have nz (i : Fin 2) (x) (h : x∈exteriorChart M L i) : x≠0 := fun eq ↦ by
    have z := h.2
    rw [eq,map_zero] at z
    exact zero_ne_one z
  let pack (i : Fin 2) (x : exteriorChart M L i) := Projectivization.mk k x.val (nz i x.val x.property)
  have packIn (i : Fin 2) (x : exteriorChart M L i) : pack i x∈B := by
    obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep k x.val (nz i x.val x.property)
    have rep : (a:k) • x.val=(pack i x).rep := ha
    refine ⟨?_,?_⟩
    · change M.mapValue (pack i x).rep=0
      rw [←rep,M.quadraticValue_scale,x.property.1,smul_zero]
    change L (pack i x).rep≠0
    intro van
    have at_i := congrFun van i
    rw [←rep,map_smul,Pi.smul_apply,smul_eq_mul,x.property.2,mul_one] at at_i
    exact a.ne_zero at_i
  have covered (p : Point k 4) (hp : p∈B) : ∃ i,p∈Set.range (pack i) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show L p.rep≠0 from hp.2)
    have h : L p.rep i≠0 := hi
    let x := (L p.rep i)⁻¹ • p.rep
    have member : x∈exteriorChart M L i := by
      refine ⟨?_,?_⟩
      · rw [show x=_ from rfl,M.quadraticValue_scale,show M.mapValue p.rep=0 from hp.1,smul_zero]
      · change L ((L p.rep i)⁻¹ • p.rep) i=1
        rw [map_smul,Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ h]
    exact ⟨i,⟨x,member⟩,((Projectivization.mk_eq_mk_iff' k _ _ _ _).mpr ⟨_,rfl⟩).trans p.mk_rep⟩
  constructor
  · rintro ⟨finite,points⟩
    refine ⟨fun i ↦ ?_,?_⟩
    · let norm (p : Point k 4) := (L p.rep i)⁻¹ • p.rep
      apply (finite.image norm).subset
      intro x hx
      let p := pack i ⟨x,hx⟩
      obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep k x (nz i x hx)
      have rep : (a:k) • x=p.rep := ha
      refine ⟨p,packIn i ⟨x,hx⟩,?_⟩
      change (L p.rep i)⁻¹ • p.rep=x
      rw [←rep,map_smul,Pi.smul_apply,smul_eq_mul,hx.2,mul_one,inv_smul_smul₀ a.ne_zero]
    · obtain ⟨p,h⟩ := points
      obtain ⟨i,x,_⟩ := covered p h
      exact ⟨i,x.val,x.property⟩
  · rintro ⟨finite,i,x,member⟩
    refine ⟨?_,pack i ⟨x,member⟩,packIn i ⟨x,member⟩⟩
    have each (j) : (Set.range (pack j)).Finite := by
      let _ := (finite j).to_subtype
      exact Set.finite_range _
    exact (Set.finite_iUnion each).subset fun p hp ↦ Set.mem_iUnion.mpr (covered p hp)

/-- A rectangular matrix witness for the whole line-plus-points predicate. -/
theorem exteriorFrame (M : NormalForms k 4 f) : lineAndPoints M.base ↔
    ∃ A : Matrix (Fin 2) (Fin 4) k,A.rank=2 ∧ (∀ x,A*ᵥx=0 → M.mapValue x=0) ∧
      (∀ i,(exteriorChart M A.mulVecLin i).Finite) ∧ ∃ i,(exteriorChart M A.mulVecLin i).Nonempty := by
  constructor
  · rintro ⟨U,two,line,finite,points⟩
    have dim := U.finrank_quotient_add_finrank
    rw [finrank_fin_fun,two] at dim
    let q := (finBasisOfFinrankEq k (Vec k 4 ⧸ U) (show finrank k (Vec k 4 ⧸ U)=2 by omega)).equivFun
    let L := q.toLinearMap.comp U.mkQ
    have sur : Function.Surjective L := q.surjective.comp U.mkQ_surjective
    have ker : L.ker=U := by
      ext x
      change q (U.mkQ x)=0 ↔ x∈U
      rw [q.map_eq_zero_iff]
      exact Submodule.Quotient.mk_eq_zero U
    let A := L.toMatrix'
    have same : A.mulVecLin=L := LinearMap.mulVecLin_toMatrix' _
    have rank := (Matrix.mulVec_surjective_iff_rank_eq_card.mp (show Function.Surjective A.mulVecLin from same ▸ sur))
    refine ⟨A,by simpa using rank,fun x hx ↦ quaternaryBaseLine_values M U line _ ?_,?_⟩
    · rw [←ker,←same]
      exact hx
    apply (chartPoints M _).mp
    rw [same,ker]
    exact ⟨finite,points⟩
  · rintro ⟨A,two,line,finite,point⟩
    have dim := A.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,two,finrank_fin_fun] at dim
    have twoKer : finrank k A.mulVecLin.ker=2 := by omega
    exact ⟨A.mulVecLin.ker,twoKer,fun p hp ↦ line p.rep hp,(chartPoints M _).mpr ⟨finite,point⟩⟩

end DimensionGrowth.LinePoint
