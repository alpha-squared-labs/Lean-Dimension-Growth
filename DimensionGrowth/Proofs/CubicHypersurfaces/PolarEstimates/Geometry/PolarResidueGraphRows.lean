/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarGoodIntegerGraphs
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarIntegerGraphs
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarAffineSlices
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes

/-! Select the graph on the geometric polar of the actual reduced shift
and use precisely its matrix in the completion on the original box. -/

public noncomputable section
open MvPolynomial Matrix Module NumberField
open scoped Classical SchwartzMap
namespace DimensionGrowth

variable {k : Type} [Field k] {m s D : ℕ}

private def graphMatrix (u : Fin (m*s) → Fin (D+1)) : Matrix (Fin s) (Fin m) (Fin (D+1)) :=
  Matrix.of fun j i ↦ u (finProdFinEquiv (i,j))

private theorem integerGraph_value (u : Fin (m*s) → Fin (D+1)) (x : Vec k m) :
    chartSectionMap finSumFinEquiv (fun j ↦ ((u j).val:k)) x =
      Fin.append x ((polarIntegerGraph k (graphMatrix u)).mulVecLin x) := by
  funext j
  cases j using Fin.addCases <;>
    simp [chartSectionMap,chartVector,entryMatrix,graphMatrix,polarIntegerGraph,Matrix.vecMul,Matrix.mulVec,
      dotProduct,mul_comm,-Fin.natAdd_eq_addNat]

private theorem integerGraph_geometricTop {a : ℕ} (u : Fin (m*s) → Fin (D+1)) (H : Poly k (m+s))
    (hom : H.IsHomogeneous a) (large : a<ringChar k) :
    geometric (freezeTrailing (0:Vec k s) (linearPullback (polarGraphShear (polarIntegerGraph k (graphMatrix u)).mulVecLin) H)) =
      linearPullback (chartSectionMap finSumFinEquiv (fun j ↦ ((u j).val:Alg k))) (geometric H) := by
  let L := (polarIntegerGraph k (graphMatrix u)).mulVecLin
  let A := freezeTrailing (0:Vec k s) (linearPullback (polarGraphShear L) H)
  let B := linearPullback (chartSectionMap finSumFinEquiv fun j ↦ ((u j).val:k)) H
  have zero : A-B=0 := by
    by_contra ne
    have hA : A.IsHomogeneous a := homogeneous_freezeTrailing_zero (homogeneous_linearPullback _ hom)
    have hB : B.IsHomogeneous a := homogeneous_linearPullback _ hom
    obtain ⟨v,hit⟩ := positiveChar_boundedPolynomialValue (A-B) ne (hA.sub hB).totalDegree_le large
    apply hit
    rw [map_sub,sub_eq_zero]
    change eval _ (freezeTrailing _ (linearPullback _ H))=eval _ (linearPullback _ H)
    rw [eval_freezeTrailing,eval_linearPullback,eval_linearPullback,polarGraphShear_append,zero_add,integerGraph_value]
  change geometric A=_
  rw [sub_eq_zero.mp zero]
  change map (algebraMap k (Alg k)) (linearPullback _ H)=_
  rw [blockGraph_baseChange]
  simp only [Function.comp_def,map_natCast,geometric]

/-- From the ambient singular polar dimension one obtains a single
admissible bounded matrix for the two leading forms at this very prime. -/
theorem polarResidue_goodIntegerGraph (r s d : ℕ) (head : 2≤r) :
    ∃ D p₀ : ℕ, ∀ (k : Type) [Field k], p₀<ringChar k →
      ∀ (F : Poly k ((r+1)+(s+1))) (h : Vec k ((r+1)+(s+1))), F.IsHomogeneous 3 → polar F h≠0 →
      dimAtMost (singularCone (geometric F)) (s+1:ℕ) →
      dimAtMost (polarInfinity (geometric F) (algebraMap k (Alg k) ∘ h)) (s+1+d:ℕ) →
      ∃ W : Matrix (Fin (s+1)) (Fin (r+1)) (Fin (D+1)),
        let L := (polarIntegerGraph k W).mulVecLin
        let F' := linearPullback (polarGraphShear L) F
        let v := Fin.append (front h) (back h-L (front h))
        let f := freezeTrailing (0:Vec k (s+1)) F'
        let q := freezeTrailing (0:Vec k (s+1)) (polar F' v)
        f≠0 ∧ q≠0 ∧ singularCone (geometric f)⊆{0} ∧
          affineDim {x | eval x (geometric q)=0 ∧ eval x (geometric f)=0}=↑((r+1)-2) ∧
          dimAtMost (singularCI ![geometric q,geometric f]) d ∧ (d=0 → singularCI ![geometric q,geometric f]⊆{0}) := by
  obtain ⟨D,select⟩ := polarPair_goodIntegerGraph r s d (by omega)
  refine ⟨D,max 3 D,?_⟩
  intro k _ high F h hom nonzero dimF dimS
  let Q := polar F h
  have qh : Q.IsHomogeneous 2 := cubicPolar_homogeneous hom h
  have qn : geometric Q≠0 := (map_ne_zero_iff _ (map_injective _ (algebraMap k (Alg k)).injective)).mpr nonzero
  have qmap : polar (geometric F) (algebraMap k (Alg k) ∘ h)=geometric Q := by
    simp only [Q,geometric,polar,smul_eq_C_mul,pderiv_map,Function.comp_apply,map_sum,map_mul,map_C]
  change dimAtMost (singularCI ![polar (geometric F) (algebraMap k (Alg k) ∘ h),geometric F]) _ at dimS
  rw [qmap] at dimS
  obtain ⟨nf,dimZ⟩ := polarPair_ambientDimension (hom.map _) (qh.map _) qn (by omega) dimF
  obtain ⟨u,good⟩ := select (Alg k) (((le_max_right 3 D).trans_lt high).trans_eq (Algebra.ringChar_eq k (Alg k)))
    (geometric Q) (geometric F) (qh.map _) (hom.map _) nf dimF dimZ dimS
  let W := graphMatrix u
  let L := (polarIntegerGraph k W).mulVecLin
  let v := Fin.append (front h) (back h-L (front h))
  let F' := linearPullback (polarGraphShear L) F
  let f := freezeTrailing (0:Vec k (s+1)) F'
  let q := freezeTrailing (0:Vec k (s+1)) (polar F' v)
  have shift : polarGraphShear L v=h := by
    rw [show v=Fin.append _ _ from rfl,polarGraphShear_append,sub_add_cancel]
    exact Fin.append_castAdd_natAdd
  have pull : polar F' v=linearPullback (polarGraphShear L) Q := by
    rw [show F'=linearPullback _ _ from rfl,polar_linearPullback,shift]
  have sf := integerGraph_geometricTop u F hom ((le_max_left 3 D).trans_lt high)
  have sq := integerGraph_geometricTop u Q qh (by omega)
  change geometric f=_ at sf
  have sq' : geometric q=linearPullback (chartSectionMap finSumFinEquiv (fun j ↦ ((u j).val:Alg k))) (geometric Q) := by
    rw [show q=freezeTrailing _ (polar F' v) from rfl,pull]
    exact sq
  obtain ⟨nq,nf',smooth,dimension,sing,clean⟩ := good
  rw [←sf] at nf' smooth dimension sing clean
  rw [←sq'] at nq dimension sing clean
  exact ⟨W,fun z ↦ nf' ((congrArg (map (algebraMap k (Alg k))) (show f=0 from z)).trans (map_zero _)),
    fun z ↦ nq ((congrArg (map (algebraMap k (Alg k))) (show q=0 from z)).trans (map_zero _)),
    smooth,dimension,sing,clean⟩

/-- The three low-jump rows of `Claim.codimensionAtLeastFive` in the original coordinates. Only the
dimension of the actual ambient singular polar is tested. The graph is
chosen after both original primes and the shift. -/
theorem polarSlice_stratumCorrelation (slice : Claim.polarSlice) (weil : Claim.smoothLeadingFormSum)
    (budget : Claim.arithmeticDisplacementBudget) (K : Type) [Field K] [NumberField K]
    (r s : ℕ) (hm : r+1∈[5,6]) (smooth : Bool) (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K))
    (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ)) (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (ao : 1≤A) :
    ∃ C ≥ (0:ℝ), ∃ p₀ : ℕ, ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (_ht : 0<t), t^(finrank ℚ K)=B →
      (∀ j (x : Vec (𝓞 K) j),cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      ∀ (I J : Ideal (𝓞 K)) (_sm : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), I≠J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)], p₀ < ringChar (𝓞 K ⧸ J) → Fintype.card (𝓞 K ⧸ J)=ringChar (𝓞 K ⧸ J) →
        ∀ (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → ∀ (F : Poly (𝓞 K ⧸ J) ((r+1)+(s+1))), F.IsHomogeneous 3 →
        ∀ h : Vec (𝓞 K) ((r+1)+(s+1)), (∀ i, h i∈I ∧ integralWidth (h i:K) (A*B)) →
        let red := Ideal.Quotient.mk J
        polar F (red ∘ h)≠0 → dimAtMost (singularCone (geometric F)) (s+1:ℕ) →
        dimAtMost (polarInfinity (geometric F) (algebraMap (𝓞 K ⧸ J) (Alg (𝓞 K ⧸ J)) ∘ (red ∘ h)))
          (s+1+(if smooth then 0 else 1):ℕ) →
        ∀ f : Vec (𝓞 K) ((r+1)+(s+1)) →₀ ℝ, (∀ y,f y=cutoffProduct b u t y*centeredReal F (red ∘ y)) →
        |finiteShiftPair f f h| ≤ C*B^(((s+1:ℕ):ℝ)+polarSliceExponent (r+1) smooth) := by
  let d : ℕ := if smooth then 0 else 1
  have head : 2≤r := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hm;omega
  obtain ⟨D,p,graph⟩ := polarResidue_goodIntegerGraph r s d head
  obtain ⟨C,cp,v,B₀,count⟩ := polarSlice_integerGraphCorrelation slice weil budget K (r+1) (s+1) D hm smooth b u w hw A ao
  refine ⟨C,cp,max p v,B₀,?_⟩
  intro B high t ht vol width I J sm big distinct
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ ch prime ψ nt F hom h box red nonzero dimF dimS
  obtain ⟨W,nf,nq,clean,dimension,small,empty⟩ := graph (𝓞 K ⧸ J) ((le_max_left ..).trans_lt ch) F (red ∘ h)
    hom nonzero dimF dimS
  apply count B high t ht vol width I J sm big distinct ((le_max_right ..).trans_lt ch) prime ψ nt F hom h box W nf nq clean dimension
  · apply dimAtMost_of_affineDim_le
    apply (affineDim_le_of_dimAtMost small).trans
    exact_mod_cast (show d≤1 by cases smooth <;> decide)
  · intro eq
    exact empty (by simp [d,eq])

end DimensionGrowth
