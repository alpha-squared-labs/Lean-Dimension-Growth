/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryEndpointStrata
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSixNonopposite
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSinglePhase
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.EllipticPencils.FiveTernarySquareCentre

/-! The nonopposite scalar fibre for six ternary quadrics, including
both zero endpoints. Outside the locus where the covector is proportional
to the displacement square, neither endpoint can have zero output. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- All ternary quadrics occur, so their only common affine zero is zero
over the actual field of the frame, in every characteristic. -/
theorem sixTernary_mapValue_zero (M : NormalForms k 3 6) (x : Vec k 3) :
    M.mapValue x=0 ↔ x=0 := by
  refine ⟨fun h ↦ ?_,fun h ↦ h ▸ M.quadraticValue_origin⟩
  obtain ⟨T,read⟩ := sixTernary_outputCoordinates M
  have S : vecMulVec x x=0 := by rw [←sixTernarySymmetric_square,←read,h,map_zero,map_zero]
  funext i
  exact (mul_eq_zero.mp (show x i*x i=0 from congrFun (congrFun S i) i)).elim id id

theorem sixTernary_base_empty (M : NormalForms k 3 6) : M.base=∅ :=
  Set.eq_empty_iff_forall_notMem.mpr (fun p h ↦ p.rep_ne_zero ((sixTernary_mapValue_zero M p.rep).mp h))

/-- Over any field, even before base change, an aligned nonopposite
endpoint equation with nonzero displacement has all its input coordinates
on the same line as that displacement. -/
theorem sixTernary_radial_input (M : NormalForms k 3 6) {p x : Vec k 3} (np : p≠0)
    (b r a : k) (ns : b+r≠0)
    (eq : b • M.mapValue x+r • M.mapValue (x+p)=a • M.mapValue p) :
    ∃ t : k, x=t • p := by
  obtain ⟨T,read⟩ := sixTernary_outputCoordinates M
  let D := sixTernarySymmetric.comp T.toLinearMap
  have matrix := congrArg D eq
  simp only [map_add,map_smul,D,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,read,sixTernarySymmetric_square] at matrix
  have entries (i j : Fin 3) : b*(x i*x j)+r*((x i+p i)*(x j+p j))=a*(p i*p j) :=
    congrFun (congrFun matrix i) j
  obtain ⟨j,nj⟩ := Function.ne_iff.mp np
  change p j≠0 at nj
  refine ⟨x j/p j,funext fun i ↦ ?_⟩
  have minors : (b+r)*(x i*p j-p i*x j)^2=0 := by
    linear_combination (p j)^2*entries i i-2*p i*p j*entries i j+(p i)^2*entries j j
  have vanish : x i*p j-p i*x j=0 := by
    have h := (mul_eq_zero.mp minors).resolve_left ns
    simpa using h
  change x i=(x j/p j)*p i
  field_simp
  linear_combination vanish

/-- Reinstating zero endpoints adds solutions only on the radial output
locus. This applies also to the zero displacement. -/
theorem sixTernary_full_eq_two (M : NormalForms k 3 6) (p : Vec k 3) (v : Vec k 6)
    (outside : ¬∃ a : k, v=a • M.mapValue p) :
    fullEndpointFiber M p v=twoEndpointFiber M p v := by
  refine Set.Subset.antisymm ?_ ?_
  swap
  · intro z h
    exact ⟨h.1,h.2.2.2⟩
  intro z hz
  let x : Vec k 3 := front z
  let b := (back (m:=3) z) 0
  let r := (back (m:=3) z) 1
  have eq : b • M.mapValue x+r • M.mapValue (x+p)= -v := hz.2
  refine ⟨hz.1,?_,?_,hz.2⟩
  · intro h
    have zero : x=0 := (sixTernary_mapValue_zero M x).mp h
    rw [zero,M.quadraticValue_origin,smul_zero,zero_add,zero_add] at eq
    exact outside ⟨-r,by rw [neg_smul,eq,neg_neg]⟩
  · intro h
    have zero : x+p=0 := (sixTernary_mapValue_zero M (x+p)).mp h
    have neg : M.mapValue (-p)=M.mapValue p := by simpa using M.quadraticValue_scale p (-1)
    rw [zero,M.quadraticValue_origin,smul_zero,add_zero,add_eq_zero_iff_eq_neg.mp zero,neg] at eq
    exact outside ⟨-b,by rw [neg_smul,eq,neg_neg]⟩

variable [IsAlgClosed k]

/-- All fibres of the unmasked incidence have dimension at most two. -/
theorem sixTernary_fullEndpoint_dimension (M : NormalForms k 3 6) (p : Vec k 3) (v : Vec k 6) :
    dimAtMost (fullEndpointFiber M p v) 2 :=
  quadraticEndpointEquation_dimension M p v (d:=0)
    (fun y ↦ affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite
      (M.baseFree_fibre_finite (sixTernary_base_empty M) y))) _
    (fun _ hz ↦ ⟨hz.2,right_ne_zero_of_mul hz.1⟩)

/-- In the nine original displacement and output parameters, the
positive-dimensional unmasked fibres occupy dimension at most seven. -/
theorem sixTernary_fullEndpoint_positive (M : NormalForms k 3 6) :
    dimAtMost {z : Vec k (3+6) | 1≤affineDim (fullEndpointFiber M (front z) (back z))} 7 := by
  obtain ⟨_,cover⟩ := largeFibreCover (3+6) (3+2) ((3+6)+(3+2)+(6+5)+1) 7 0
  obtain ⟨_,_,dim,sub⟩ := cover k _ (fullEndpointFamily_complexity M) (fullEndpointFamily_dimension M)
  apply dimAtMost_subset _ dim
  intro z hz
  apply sub
  change ¬dimAtMost {x | Fin.append z x∈fullEndpointFamily M} (0:ℕ)
  rw [fullEndpointFamily_fibre]
  intro low
  exact (by decide : ¬(1:WithBot ℕ∞)≤0) (hz.trans (affineDim_le_of_dimAtMost low))

/-- The two-dimensional unmasked fibres occupy dimension at most four.
For nonzero normal displacement their output covector is proportional
to its square. The bound includes the fibres over zero displacement. -/
theorem sixTernary_fullEndpoint_high (M : NormalForms k 3 6) :
    (∀ (p : Vec k 3) (v : Vec k 6), p≠0 → 2≤affineDim (fullEndpointFiber M p v) →
      ∃ a : k, v=a • M.mapValue p) ∧
    dimAtMost {z : Vec k (3+6) | 2≤affineDim (fullEndpointFiber M (front z) (back z))} 4 := by
  have lift (p : Vec k 3) (v : Vec k 6) (high : 2≤affineDim (fullEndpointFiber M p v)) :
      (∃ a : k, v=a • M.mapValue p) ∨ 2≤affineDim (twoEndpointFiber M p v) := by
    by_cases radial : ∃ a : k, v=a • M.mapValue p
    · exact Or.inl radial
    · exact Or.inr (sixTernary_full_eq_two M p v radial ▸ high)
  refine ⟨fun p v np high ↦ (lift p v high).elim id (sixTernary_twoEndpoint_alignment M np v),?_⟩
  let T := {z : Vec k (3+6) | 2≤affineDim (twoEndpointFiber M (front z) (back z))}
  have small : dimAtMost T 4 := by
    rcases sixTernary_twoEndpoint_codimension M with eq | ⟨_,cap⟩
    · exact Or.inl eq
    · exact dimAtMost_of_affineDim_le _ cap
  exact dimAtMost_subset (fun z hz ↦ lift (front z) (back z) hz)
    (dimAtMost_union (ternaryEndpoint_proportional_dimension M) small)

end DimensionGrowth
