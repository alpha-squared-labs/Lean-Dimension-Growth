/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockOppositeAverage
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements

/-! At both scales used in the count using smooth cubic slices all original shifts outside the reduced
vertex enter a single normalized bound. -/

public noncomputable section
open NumberField MvPolynomial Module Matrix
open scoped SchwartzMap Classical
namespace DimensionGrowth

/-- For a geometric or finite-field cubic in odd characteristic the zero
Hessian shifts are exactly the vector vertex defined by the first polar. -/
theorem cubicHessianRank_zero_iff_vertex {k : Type} [Field k] [NeZero (2:k)] {n : ℕ}
    (F : Poly k n) (hom : F.IsHomogeneous 3) (h : Vec k n) : (hessian F h).rank=0 ↔ h∈vertex F := by
  constructor
  · intro rank
    let ι := algebraMap k (Alg k)
    let G := geometric F
    let v := extendVec ι h
    let M := hessian G v
    let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
    have dim : finrank (Alg k) M.mulVecLin.range=0 :=
      (Matrix.finrank_range_mulVecLin M).trans ((geometricHessian_rank F h).trans rank)
    have lin := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp dim)
    have matrix : M=0 := Matrix.mulVecLin_injective (by simpa using lin)
    have van : v∈(cubicHessianMap G).ker := (cubicHessianMap_apply (hom.map ι) v).trans matrix
    have homG : G.IsHomogeneous 3 := hom.map ι
    rw [cubicHessianMap_ker homG] at van
    have change : map ι (polar F h)=polar G v := by
      simp only [polar,G,v,ι,geometric,map_sum,smul_eq_C_mul,map_mul,MvPolynomial.map_C,pderiv_map,extendVec]
    change polar F h=0
    apply MvPolynomial.map_injective ι ι.injective
    rw [change,map_zero]
    exact van
  · intro vert
    rw [←cubicHessianMap_apply hom]
    change (quadricHessian k n (polar F h)).rank=0
    rw [show polar F h=0 from vert,map_zero,Matrix.rank_zero]

/-- Full opposite-scalar contribution outside the reduced vertex, at
theta=1/5 for at least eight smooth coordinates or theta=2/9 for nine.
The original displacement set can be any subset of the admissible pool. -/
theorem smoothBlockOpposite_nonvertexAverage (K : Type) [Field K] [NumberField K] (m s : ℕ)
    (b : Module.Basis (Fin (Module.finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (hA : 1≤A) (θ : ℝ)
    (scales : (8≤m ∧ θ=1/5) ∨ (m=9 ∧ θ=2/9)) :
    ∃ C ≥ (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(Module.finrank ℚ K)=B →
      (∀ j (x : Vec (𝓞 K) j),cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
      let L := B^θ
      ∀ (P Q : Ideal (𝓞 K)) (_small : P∈primeDyad K (B^(1-θ))) (big : Q∈primeDyad K (B^(1+θ))), Q≠P →
      letI : Q.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field Q
      ∀ [Fintype (𝓞 K ⧸ Q)] (ψ : AddChar (𝓞 K ⧸ Q) ℂ), ψ≠1 → 3<ringChar (𝓞 K ⧸ Q) →
      ∀ (F : Poly (𝓞 K ⧸ Q) (m+s)), F.IsHomogeneous 3 → singularCone (geometric (freezeTrailing (0:Vec (𝓞 K ⧸ Q) s) F))⊆{0} →
      ∀ D : Finset (Vec (𝓞 K) (m+s)), (D:Set _)⊆shiftPool (K:=K) (m+s) P (A*B) →
      let red := fun x : Vec (𝓞 K) (m+s) ↦ (Ideal.Quotient.mk Q) ∘ x
      (∀ h∈D,red h∉vertex F) →
      (∑ h∈D,‖∑' x,shiftProduct b w t ht h x*(oppositePhysicalKernel F (red h) (red x):ℂ)‖)/L^(m+s)
        ≤C*B^(((m+s:ℕ):ℝ)-3-θ) := by
  let n := m+s
  have hm : 1≤m := by rcases scales with ⟨hm,_⟩|⟨rfl,_⟩ <;> omega
  have tp : 0<θ := by rcases scales with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num
  have budgets (r : ℕ) : (r≤2 → 1≤θ*((m:ℝ)-r)) ∧ (3≤r → 2≤θ*m+(1-3*θ)*r/2) := by
    rcases scales with ⟨hm,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨(smoothBlockOpposite_scales _ r hm).1,(smoothBlockOpposite_scales _ r hm).2.1⟩
    · have spec := smoothBlockOpposite_scales 9 r (by decide)
      exact ⟨fun lo ↦ (spec.2.2.1 lo).le,spec.2.2.2.1⟩
  have stratum (i : Fin n) := smoothBlockOpposite_rankAverage K m s (i.val+1) hm (by omega) i.isLt
    b u w hw A hA θ tp (budgets _).1 (budgets _).2
  choose c cp threshold bound using stratum
  refine ⟨∑ i,c i,Finset.sum_nonneg (fun i _ ↦ cp i),∑ i,max 0 (threshold i),?_⟩
  intro B large t ht scale outer L P Q small big distinct
  let : Q.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field Q
  intro _ ψ nontriv prime F hom smooth D pool red outside
  let k := 𝓞 K ⧸ Q
  change 3<ringChar k at prime
  have two : (2:k)≠0 := fun zero ↦ (by omega : ¬ringChar k≤2)
    (Nat.le_of_dvd (by decide) ((ringChar.spec k 2).mp (by simpa using zero)))
  let : NeZero (2:k) := ⟨two⟩
  let R (h : Vec (𝓞 K) n) := (hessian F (red h)).rank
  have fits (h) : R h≤n := by simpa only [Fintype.card_fin] using (hessian F (red h)).rank_le_card_height
  have positive (h) (hh : h∈D) : 0<R h := Nat.pos_of_ne_zero (fun z ↦ outside h hh ((cubicHessianRank_zero_iff_vertex F hom _).mp z))
  let I (h : Vec (𝓞 K) n) : Fin n := ⟨R h-1,by have := fits h;dsimp only [n] at *; omega⟩
  let T (i : Fin n) := D.filter (fun h ↦ I h=i)
  let Y (h : Vec (𝓞 K) n) := ‖∑' x,shiftProduct b w t ht h x*(oppositePhysicalKernel F (red h) (red x):ℂ)‖
  have rank (i : Fin n) (h) (inT : h∈T i) : R h=i.val+1 := by
    obtain ⟨hh,eq⟩ := Finset.mem_filter.mp inT
    have eqv : R h-1=i.val := congrArg Fin.val eq
    have pos := positive h hh
    omega
  have each (i : Fin n) : (∑ h∈T i,Y h)/L^n≤c i*B^((n:ℝ)-3-θ) := by
    have high : threshold i≤B := (le_max_right 0 _).trans <|
      (Finset.single_le_sum (fun j (_ : j∈(Finset.univ:Finset (Fin n))) ↦ le_max_left 0 (threshold j)) (Finset.mem_univ i)).trans large
    exact bound i B high t ht scale outer P Q small big distinct ψ nontriv prime F hom smooth (T i)
      (fun h hh ↦ pool (Finset.mem_filter.mp hh).1) (rank i)
  have total : (∑ i : Fin n,∑ h∈T i,Y h)=∑ h∈D,Y h := Finset.sum_fiberwise D I Y
  calc
    _ = ∑ i : Fin n,(∑ h∈T i,Y h)/L^n := by rw [←Finset.sum_div,total]
    _ ≤ ∑ i : Fin n,c i*B^((n:ℝ)-3-θ) := Finset.sum_le_sum fun i _ ↦ each i
    _ = _ := (Finset.sum_mul ..).symm

end DimensionGrowth
