/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilFrameSegments
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicMonomialWeights
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeCentre
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements

/-! An adapted weight permutation for the six effective variables in
the hyperplane case of `Claim.hyperplaneSpan`. Its two other positions belong to a genuine
transverse direction and to the vertex of the hyperplane section. -/

public noncomputable section
open Module Submodule MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

/-- A pullback by columns supported at the indicated weights inherits
all the monomial weight inequalities. Mixed third partials detect
repeated indices as well as squarefree monomials. -/
theorem normalWeights_supportedCubicPullback {n m : ℕ} (G : Poly k n) (hom : G.IsHomogeneous 3)
    (w : Vec ℝ n) (v : Vec ℝ m) (J : Vec k m →ₗ[k] Vec k n) (weights : normalWeights G w)
    (bounds : ∀ i, 0≤v i ∧ v i≤1) (supported : ∀ i, supportedAtWeight w (v i) (J (Pi.single i 1))) :
    normalWeights (linearPullback J G) v := by
  classical
  refine ⟨bounds,fun d member ↦ ?_⟩
  have degree : d.degree=3 := by
    rw [Finsupp.degree_eq_weight_one]
    exact (homogeneous_linearPullback J hom) (mem_support_iff.mp member)
  obtain ⟨i,j,l,rfl⟩ := cubic_exponent_triple degree
  let e (p : Fin m) : Vec k m := Pi.single p 1
  have axis (F : Poly k m) (p : Fin m) : polar F (e p)=pderiv p F := by simp [polar,e,Pi.single_apply,ite_smul]
  have ne := cubicMixedPartial_ne_zero (linearPullback J G) i j l (mem_support_iff.mp member)
  have mixed : cubicMixedPolar G (J (e i)) (J (e j)) (J (e l))≠0 := by
    have pull : cubicMixedPolar (linearPullback J G) (e i) (e j) (e l)=
        cubicMixedPolar G (J (e i)) (J (e j)) (J (e l)) := by
      simp only [cubicMixedPolar,polar_linearPullback,eval_linearPullback,map_zero]
    rw [←pull]
    simpa only [cubicMixedPolar,axis,eval_zero,constantCoeff_eq] using ne
  have bound := cubicMixedPolar_weight weights (supported i) (supported j) (supported l) mixed
  have single (p : Fin m) : (∑ b, ((Finsupp.single p 1 : Fin m →₀ ℕ) b:ℝ)*v b)=v p := by
    simp [Finsupp.single_apply]
  simpa only [Finsupp.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib,single] using bound

/-- Any complementary slice to the entire vertex of a hyperplane
section has full effective rank. The first polar at an arbitrary
hyperplane point is recovered by translation from the same slice. -/
theorem sectionVertex_complementEffective {n m : ℕ} (G : Poly k n) (H : Submodule k (Vec k n))
    (width : finrank k H+1=n) (J : Vec k m →ₗ[k] Vec k n) (inj : Function.Injective J)
    (disjoint : Disjoint J.range (sectionVertexSpace G H)) (cover : J.range ⊔ sectionVertexSpace G H=H) :
    effective (linearPullback J G)=m := by
  let g := linearPullback J G
  let D := Fintype.linearCombination k (fun i ↦ pderiv i g)
  have into : J.range≤H := cover ▸ le_sup_left
  have move := (sectionVertex_invariant G H width).2.2
  have ker : D.ker=⊥ := by
    apply le_antisymm ?_ bot_le
    intro w hw
    change w=0
    have vertex : w∈DimensionGrowth.vertex g := hw
    have inA : J w∈sectionVertexSpace G H := by
      refine ⟨into (J.mem_range_self w),fun y hy ↦ ?_⟩
      obtain ⟨_,⟨u,rfl⟩,a,ha,rfl⟩ := Submodule.mem_sup.mp (cover.symm ▸ hy)
      obtain ⟨p,evals,slope⟩ := affineLine_polar_evaluation G (J u+a) (J w)
      have eq : p=Polynomial.C (eval u g) := Polynomial.funext (fun t ↦ by
        rw [evals,show J u+a+t • J w=J (u+t • w)+a by rw [map_add,map_smul]; abel,
          move _ (into (J.mem_range_self _)) _ ha,←eval_linearPullback,Polynomial.eval_C]
        exact eval_add_vertex g vertex u t)
      simpa [eq] using (slope 0).symm
    have zero : J w=0 := Submodule.disjoint_def.mp disjoint _ (J.mem_range_self w) inA
    exact inj (zero.trans (map_zero J).symm)
  have count := (vertex_kernel_rank g).2
  change effective g+finrank k D.ker=m at count
  have zero := Submodule.finrank_eq_zero.mpr ker
  change effective g=m
  omega

/-- Position zero is transverse to H, positions one through six
parametrize the effective slice, and position seven spans the section
vertex. All eight positions carry one permutation of the original
weights. -/
theorem hyperplane_weightedEffectiveSection (G : Poly k 8) (hom : G.IsHomogeneous 3) (w : Vec ℝ 8)
    (H : Submodule k (Vec k 8)) (weights : normalWeights G w) (width : finrank k H+1=8)
    (line : finrank k (sectionVertexSpace G H)=1) :
    ∃ (σ : Equiv.Perm (Fin 8)) (z a : Vec k 8) (J : Vec k 6 →ₗ[k] Vec k 8),
      z∉H ∧ a∈sectionVertexSpace G H ∧ a≠0 ∧ supportedAtWeight w (w (σ 0)) z ∧
      supportedAtWeight w (w (σ 7)) a ∧ Function.Injective J ∧ Disjoint J.range (sectionVertexSpace G H) ∧
      J.range ⊔ sectionVertexSpace G H=H ∧
      (∀ i, supportedAtWeight w (w (σ (pencilSegmentIndex 1 6 (by decide) i))) (J (Pi.single i 1))) ∧
      normalWeights (linearPullback J G) (fun i ↦ w (σ (pencilSegmentIndex 1 6 (by decide) i))) ∧
      effective (linearPullback J G)=6 := by
  classical
  let A := sectionVertexSpace G H
  have sub : A≤H := fun _ ha ↦ ha.1
  obtain ⟨σ,x,support,generate,hTail,_,aTail⟩ := movingPencil_weightFrame w A A H le_rfl sub
  have dh : 8-finrank k H=1 := by omega
  have da : 8-finrank k A=7 := by change 8-finrank k (sectionVertexSpace G H)=7; omega
  rw [dh] at hTail
  rw [da] at aTail
  let j := pencilSegmentIndex (n:=8) 1 6 (by decide)
  let y := x ∘ j
  let J := Fintype.linearCombination k y
  obtain ⟨ind,dis,span⟩ := pencilSegment_complement x generate 1 6 (by decide)
  change Disjoint (Submodule.span k (Set.range y)) (columnTailSpan x 7) at dis
  change Submodule.span k (Set.range y) ⊔ columnTailSpan x 7=columnTailSpan x 1 at span
  rw [aTail] at dis span
  rw [hTail] at span
  have range : J.range=Submodule.span k (Set.range y) := Fintype.range_linearCombination k y
  rw [←range] at dis span
  have axes (i) : J (Pi.single i 1)=y i := by simp [J,Fintype.linearCombination_apply,Pi.single_apply,ite_smul]
  have supp (i) : supportedAtWeight w (w (σ (j i))) (J (Pi.single i 1)) := axes i ▸ support (j i)
  have basis : LinearIndependent k x := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank,generate,finrank_top,finrank_fin_fun,Fintype.card_fin])
  have a : x 7∈A := by
    rw [←aTail]
    exact subset_span ⟨(7:Fin 8),by decide,rfl⟩
  have outside : x 0∉H := by
    intro hit
    obtain ⟨_,separate,_⟩ := pencilSegment_complement x generate 0 1 (by decide)
    rw [←hTail] at hit
    exact basis.ne_zero 0 (Submodule.disjoint_def.mp separate (x 0)
      (subset_span ⟨(0:Fin 1),rfl⟩) hit)
  have inj : Function.Injective J := ind.fintypeLinearCombination_injective
  exact ⟨σ,x 0,x 7,J,outside,a,basis.ne_zero 7,support 0,support 7,inj,dis,span,supp,
    normalWeights_supportedCubicPullback G hom w _ J weights (fun i ↦ weights.1 (σ (j i))) supp,
    sectionVertex_complementEffective G H width J inj dis span⟩

end DimensionGrowth
