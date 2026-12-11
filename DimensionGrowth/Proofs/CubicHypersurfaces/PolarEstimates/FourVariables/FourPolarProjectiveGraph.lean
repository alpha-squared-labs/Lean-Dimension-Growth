/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJacobianGraphs
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarCubicGraphTest
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJacobianGraphs
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarCubicGraphTest
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicRestrictions

/-! General graph sections of the homogenized midpoint complete
intersection. Neither of the two ambient hypersurfaces is required
to have a smooth restriction. Only singularities of the pair matter. -/

public noncomputable section
open MvPolynomial Module Matrix
open scoped Classical
namespace DimensionGrowth

/-- The pure cubic normal contributes no new tangencies on a general
graph. The cubic may have singular points on every projective graph. -/
private theorem graphSection_pureCubicNormal (r s n : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (F : Poly k (n+1)) (e : Fin (r+1) ⊕ Fin (s+1) ≃ Fin (n+1)),
      F.IsHomogeneous 3 → F≠0 →
      ∃ P : Poly k ((r+1)*(s+1)), P≠0 ∧ P.totalDegree≤D ∧ ∀ W, eval W P≠0 →
        ∀ x∈chartSection e W, x≠0 → eval x F=0 → chartInHyperplane e W (gradientAt F x) → gradientAt F x=0 := by
  obtain ⟨D,test⟩ := boundedFibrePolynomial (h:=(r+1)*(s+1)) (n+1) ((s+1)+2+((r+1)+3)) 0
    (Fin (n+1) × Fin (n+1)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  refine ⟨D,?_⟩
  intro k _ _ F e hom nz
  have size : (r+1)+(s+1)=n+1 := by simpa using Fintype.card_congr e
  have eq : n+r*s=(r+1)*(s+1) := by rw [Nat.add_mul,Nat.mul_add];omega
  obtain ⟨P,np,deg,good⟩ := test k (fun p ↦ tangentChart F e p.1 p.2)
    (fun p ↦ cubicTangent_bound hom.totalDegree_le e ..) (fun p ↦ by
      simpa only [eq,Nat.add_zero] using smoothMarked_dim F nz e p.1 p.2)
  refine ⟨P,np,deg,?_⟩
  intro W hit x hx nx on orth
  by_contra nonzero
  obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by by_contra! van;exact nx (funext van)
  obtain ⟨j,hj⟩ : ∃ j,gradientAt F x j≠0 := by by_contra! van;exact nonzero (funext van)
  apply puncturedLine_positiveDim _ x i hi _ (good W hit (i,j))
  intro a na
  apply (tangentChart_mem F e i j W (a • x)).mpr
  have scaled : a • x∈chartSection e W := by
    rw [←chartSectionMap_range] at hx ⊢
    exact Submodule.smul_mem _ a hx
  refine ⟨scaled,(hom.eval_smul a x).trans (by rw [on,mul_zero]),?_,mul_ne_zero na hi,?_⟩
  · apply (chartInHyperplane_iff ..).mpr
    intro y hy
    rw [cubicGradient_smul hom]
    change y ⬝ᵥ (a^2 • gradientAt F x)=0
    rw [dotProduct_smul,show y ⬝ᵥ gradientAt F x=0 from
      (chartInHyperplane_iff ..).mp orth y hy,smul_zero]
  · rw [cubicGradient_smul hom];exact mul_ne_zero (pow_ne_zero _ na) hj

/-- A graph with transverse pure and mixed conormal charts introduces
no singular points outside the ambient singular scheme of the pair. -/
private theorem pairGraph_singularMapsTo {k : Type} [Field k] {n r s : ℕ} (Q F : Poly k n)
    (e : Fin r ⊕ Fin s ≃ Fin n) (W : Vec k (r*s)) (cubic : F.IsHomogeneous 3)
    (pure : ∀ x∈chartSection e W, x≠0 → eval x F=0 → chartInHyperplane e W (gradientAt F x) → gradientAt F x=0)
    (mixed : ∀ x∈chartSection e W, x≠0 → eval x Q=0 → eval x F=0 → ∀ c : k,
      chartInHyperplane e W (gradientAt Q x + c • gradientAt F x) → gradientAt Q x + c • gradientAt F x=0) :
    let L := chartSectionMap e W
    Set.MapsTo L (singularCI ![linearPullback L Q,linearPullback L F]) (singularCI ![Q,F] ∩ chartSection e W) := by
  intro L y hy
  let x := L y
  have mem : x∈chartSection e W := chartVector_mem e W y
  have qx : eval x Q=0 := (eval_linearPullback L y Q).symm.trans (hy.1 0)
  have fx : eval x F=0 := (eval_linearPullback L y F).symm.trans (hy.1 1)
  refine ⟨⟨by simpa [Fin.forall_fin_succ] using And.intro qx fx,(pairRank ..).mpr ?_⟩,mem⟩
  by_cases zero : x=0
  · left
    funext j
    change eval x (pderiv j F)=0
    rw [zero,eval_zero]
    exact (show (pderiv j F).IsHomogeneous 2 from cubic.pderiv).coeff_eq_zero (by simp)
  have pull (v : Vec k r) (G : Poly k n) : dot (L v) (gradientAt G x)=dot v (gradientAt (linearPullback L G) y) := by
    rw [←eval_polar_eq_dot_gradient,←eval_linearPullback L y,←polar_linearPullback,eval_polar_eq_dot_gradient]
  obtain van|⟨c,rel⟩ := (pairRank ..).mp hy.2
  · apply Or.inl (pure x mem zero fx ((chartInHyperplane_iff ..).mpr ?_))
    intro z hz
    obtain ⟨v,rfl⟩ := (chartSectionMap_range e W).ge hz
    change dot (L v) (gradientAt F x)=0
    rw [pull,van];exact dotProduct_zero _
  · have tangent : chartInHyperplane e W (gradientAt Q x+(-c) • gradientAt F x) := by
      apply (chartInHyperplane_iff ..).mpr
      intro z hz
      obtain ⟨v,rfl⟩ := (chartSectionMap_range e W).ge hz
      change (L v) ⬝ᵥ (gradientAt Q x+(-c) • gradientAt F x)=0
      rw [dotProduct_add,dotProduct_smul,show (L v) ⬝ᵥ gradientAt Q x = _ from pull v Q,
        show (L v) ⬝ᵥ gradientAt F x = _ from pull v F,rel]
      change v ⬝ᵥ (c • gradientAt (linearPullback L F) y) + (-c) • (v ⬝ᵥ gradientAt (linearPullback L F) y)=0
      rw [dotProduct_smul,neg_smul,add_neg_cancel]
    have van := mixed x mem zero qx fx (-c) tangent
    exact Or.inr ⟨c,by simpa [neg_smul] using eq_neg_of_add_eq_zero_left van⟩

/-- A bounded-degree nonzero polynomial in the full graph entries
certifies both transversality and the required dimension of the
intersection of the graph with the ambient singular locus. For d=0
its nonvanishing gives a smooth projective complete intersection. -/
theorem fourPolar_projectiveGraphTest (r s n d : ℕ) :
    ∃ D : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] (Q F : Poly k (n+1))
      (e : Fin (r+1) ⊕ Fin (s+1) ≃ Fin (n+1)),
      Q.IsHomogeneous 2 → F.IsHomogeneous 3 → F≠0 →
      dimAtMost {x | eval x Q=0 ∧ eval x F=0} ((n+1)-2:ℕ) →
      dimAtMost (singularCI ![Q,F]) (s+1+d:ℕ) →
      ∃ P : Poly k ((r+1)*(s+1)), P≠0 ∧ P.totalDegree≤D ∧ ∀ W, eval W P≠0 →
        let L := chartSectionMap e W
        dimAtMost (singularCI ![linearPullback L Q,linearPullback L F]) d := by
  obtain ⟨a,singular⟩ := graphSection_fibrePolynomial r (s+1) (n+1) ((n+1)*(n+1)+3) d (Nat.succ_pos _)
  obtain ⟨b,pure⟩ := graphSection_pureCubicNormal r s n
  obtain ⟨c,mixed⟩ := graphSection_conormalPolynomial r s (n+1)
  refine ⟨a+b+c,?_⟩
  intro k _ _ Q F e quad cubic nz dim sing
  obtain ⟨A,na,da,cut⟩ := singular k (pairSingularChart Q F) e
    (pairSingularChart_bounded quad.totalDegree_le cubic.totalDegree_le) (by rw [pairSingularChart_carrier];exact sing)
  obtain ⟨B,nb,db,pur⟩ := pure k F e cubic nz
  obtain ⟨C,nc,dc,mix⟩ := mixed k Q F e quad cubic dim
  refine ⟨A*B*C,mul_ne_zero (mul_ne_zero na nb) nc,(totalDegree_mul ..).trans
    (Nat.add_le_add ((totalDegree_mul ..).trans (Nat.add_le_add da db)) dc),?_⟩
  intro W hit L
  simp only [map_mul,mul_ne_zero_iff] at hit
  obtain ⟨J,left⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (chartSectionMap_injective e W))
  have size := cut W hit.1.1
  rw [pairSingularChart_carrier] at size
  apply dimAtMost_of_affineDim_le
  exact (linearImage_dimension_le _ _ L J (pairGraph_singularMapsTo Q F e W cubic (pur W hit.1.2) (mix W hit.2))
    (fun x _ ↦ DFunLike.congr_fun left x)).trans (affineDim_le_of_dimAtMost size)

end DimensionGrowth
