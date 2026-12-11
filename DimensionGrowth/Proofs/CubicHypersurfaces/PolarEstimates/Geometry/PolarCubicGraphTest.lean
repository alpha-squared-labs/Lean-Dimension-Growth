/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarChartFibres
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicRestrictions
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! A bounded-degree equation in the original graph entries certifies
smoothness of the cubic. It can be imposed together with other geometric
open conditions, including over residue fields. -/

public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {r s n : ℕ}

private theorem cubicTangent_bound {F : Poly k n} (hd : F.totalDegree≤3) (e : Fin r ⊕ Fin s ≃ Fin n)
    (i j : Fin n) : (tangentChart F e i j).bounded (s+2+(r+3)) := by
  let p := Fin.natAdd (r*s) (m:=n)
  have der (a : Fin n) : (rename p (pderiv a F)).totalDegree≤2 :=
    (totalDegree_rename_le ..).trans ((totalDegree_pderiv_le ..).trans (by omega))
  have eqs (l : Fin r) : (tangentEquations F e l).totalDegree≤3 := by
    apply (totalDegree_add ..).trans (max_le _ ((der _).trans (by decide)))
    apply totalDegree_finsetSum_le
    intro v _
    exact (totalDegree_mul ..).trans (by rw [totalDegree_X];have h := der (e (.inr v));dsimp only [p] at h;omega)
  apply Chart.bounded_meet (pointIncidenceChart_bounded ..)
  refine ⟨by simp,?_⟩
  intro f hf
  simp only [List.mem_append,List.mem_cons,List.mem_ofFn,List.not_mem_nil,or_false] at hf
  rcases hf with (rfl|⟨l,rfl⟩)|(rfl|rfl)
  · exact (totalDegree_rename_le ..).trans (hd.trans (by omega))
  · exact (eqs l).trans (by omega)
  · simp
  · exact (der j).trans (by omega)

/-- The open test is uniform in the algebraically closed field, the cubic,
and the graph chart. No separability of the Gauss map is required. -/
theorem graphSection_cubicSmoothPolynomial (r s n : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k (n+1)) (e : Fin (r+1) ⊕ Fin (s+1) ≃ Fin (n+1)),
      F.IsHomogeneous 3 → F≠0 → dimAtMost (singularCone F) (s+1:ℕ) →
      ∃ P : Poly k ((r+1)*(s+1)), P≠0 ∧ P.totalDegree≤D ∧ ∀ W, eval W P≠0 →
        singularCone (linearPullback (chartSectionMap e W) F) ⊆ {0} := by
  obtain ⟨D,singular⟩ := graphSection_fibrePolynomial r (s+1) (n+1) (max (n+1+1) 3) 0 (Nat.succ_pos _)
  obtain ⟨E,tangent⟩ := boundedFibrePolynomial (h:=(r+1)*(s+1)) (n+1) ((s+1)+2+((r+1)+3)) 0
    (Fin (n+1) × Fin (n+1)) (Nat.mul_pos (Nat.succ_pos r) (Nat.succ_pos s))
  refine ⟨D+E,?_⟩
  intro k _ _ F e hom nz dim
  obtain ⟨A,na,da,goodA⟩ := singular k (singularChart F) e (singularChart_bounded_general hom.totalDegree_le)
    (by simpa [singularChart_carrier] using dim)
  have size : (r+1)+(s+1)=n+1 := by simpa using Fintype.card_congr e
  have eq : n+r*s=(r+1)*(s+1) := by rw [Nat.add_mul,Nat.mul_add];omega
  obtain ⟨B,nb,db,goodB⟩ := tangent k (fun p ↦ tangentChart F e p.1 p.2)
    (fun p ↦ cubicTangent_bound hom.totalDegree_le e ..) (fun p ↦ by
      have d := smoothMarked_dim F nz e p.1 p.2
      simpa only [eq,Nat.add_zero] using d)
  refine ⟨A*B,mul_ne_zero na nb,(totalDegree_mul ..).trans (Nat.add_le_add da db),?_⟩
  intro W hit y hy
  rw [map_mul,mul_ne_zero_iff] at hit
  let L := chartSectionMap e W
  let x := L y
  change y=0
  by_contra ny
  have nx : x≠0 := fun z ↦ ny (chartSectionMap_injective e W (z.trans L.map_zero.symm))
  obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by by_contra! all;exact nx (funext all)
  obtain ⟨on,orth⟩ := (singular_linearPullback_iff L F y).mp hy
  have mem : x∈LinearMap.range L := ⟨y,rfl⟩
  have scaled (t : k) : t • x∈chartSection e W := (chartSectionMap_range e W).le ((LinearMap.range L).smul_mem t mem)
  by_cases sing : gradientAt F x=0
  · apply puncturedLine_positiveDim _ x i hi _ (goodA W hit.1)
    intro t ht
    rw [singularChart_carrier]
    exact ⟨cubicSingular_smul hom ⟨on,fun j ↦ congrFun sing j⟩ t,scaled t⟩
  obtain ⟨j,hj⟩ : ∃ j,gradientAt F x j≠0 := by by_contra! all;exact sing (funext all)
  apply puncturedLine_positiveDim _ x i hi _ (goodB W hit.2 (i,j))
  intro t ht
  apply (tangentChart_mem F e i j W (t • x)).mpr
  refine ⟨scaled t,(hom.eval_smul t x).trans (by rw [show eval x F=0 from on,mul_zero]),?_,mul_ne_zero ht hi,?_⟩
  · apply (chartInHyperplane_iff ..).mpr
    intro v hv
    rw [cubicGradient_smul hom]
    change v ⬝ᵥ (t^2 • gradientAt F x)=0
    rw [dotProduct_smul,show v ⬝ᵥ gradientAt F x=0 from orth v ((chartSectionMap_range e W).ge hv),smul_zero]
  · rw [cubicGradient_smul hom]
    exact mul_ne_zero (pow_ne_zero _ ht) hj

end DimensionGrowth
