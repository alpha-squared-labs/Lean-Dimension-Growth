/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularFactorSum
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Fifth-scale rows of the complete regular-centre piece on the
marked three-output common-factor chart. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricRegularFactor

private def di (i : Fin 7) : Fin 18 := (i.castAdd 10).castAdd 1
private def vi (i : Fin 7) : Fin 18 := ((i.castAdd 3).natAdd 7).castAdd 1
private def ei (i : Fin 3) : Fin 18 := ((i.natAdd 7).natAdd 7).castAdd 1
private def mi : Fin 18 := (0 : Fin 1).natAdd 17

private def band {K : Type} [Field K] (M : Matrix (Fin 3) (Fin 7) K) (j : Fin 3) :
    Dual K (Vec K 18) :=
  (LinearMap.proj j).comp (M.mulVecLin.comp (LinearMap.pi fun i ↦ LinearMap.proj (vi i)))

private def coordinates {K : Type} [Field K] (M : Matrix (Fin 3) (Fin 7) K) :
    Fin 20 → Poly K 18 :=
  Fin.append (Fin.append (fun j ↦ X (di j)) (fun j ↦ X mi * functionalPolynomial (band M j)))
    (Fin.append (fun j ↦ X (vi j)) (fun j ↦ X (ei j)))

private theorem degrees {K : Type} [Field K] (M : Matrix (Fin 3) (Fin 7) K) (j : Fin (10+10)) :
    ((coordinates M) j).totalDegree ≤ 2 := by
  cases j using Fin.addCases (m:=10) (n:=10) with
  | left j =>
    cases j using Fin.addCases (m:=7) (n:=3) with
    | left j => simp only [coordinates,Fin.append_left,totalDegree_X];decide
    | right j =>
      simp only [coordinates,Fin.append_left,Fin.append_right]
      exact (totalDegree_mul ..).trans (by have h := (functionalPolynomial_hom (band M j)).totalDegree_le; rw [totalDegree_X];omega)
  | right j =>
    cases j using Fin.addCases (m:=7) (n:=3) <;> simp only [coordinates,Fin.append_left,Fin.append_right,totalDegree_X] <;> decide

private theorem image_mem {k K : Type} [Field k] [Field K] (ι : k →+* K)
    (L : Vec k 7 →ₗ[k] Vec k 3) (d v : Vec k 7) (η : Vec k 3) (μ : k) :
    extendVec ι (Fin.append (Fin.append d (μ • L v)) (Fin.append v η)) ∈
      parametrizedImage (a:=1) (Set.univ : Set (Vec K 17)) (coordinates (L.toMatrix'.map ι)) := by
  let x := Fin.append (extendVec ι d) (Fin.append (extendVec ι v) (extendVec ι η))
  let y : Vec K 1 := ![ι μ]
  let z := Fin.append x y
  have zd (j) : z (di j)=ι (d j) := by simp only [di,z,x,Fin.append_left,extendVec]
  have zv (j) : z (vi j)=ι (v j) := by simp only [vi,z,x,Fin.append_left,Fin.append_right,extendVec]
  have ze (j) : z (ei j)=ι (η j) := by simp only [ei,z,x,Fin.append_left,Fin.append_right,extendVec]
  have zm : z mi=ι μ := by simp only [mi,z,y,Fin.append_right,Matrix.cons_val_zero]
  have val (j) : band (L.toMatrix'.map ι) j z=ι (L v j) := by
    change ((L.toMatrix'.map ι) *ᵥ (fun i ↦ z (vi i))) j = _
    simp only [zv]
    exact (ι.map_mulVec L.toMatrix' v j).symm.trans (congrArg ι (congrFun (LinearMap.toMatrix'_mulVec L v) j))
  refine ⟨x,Set.mem_univ _,y,?_⟩
  change (fun j ↦ eval z (coordinates _ j)) = _
  funext j
  cases j using Fin.addCases (m:=10) (n:=10) with
  | left j =>
    cases j using Fin.addCases (m:=7) (n:=3) with
    | left j => simp only [coordinates,extendVec,Fin.append_left,eval_X,zd]
    | right j => simp only [coordinates,extendVec,Fin.append_left,Fin.append_right,map_mul,eval_X,
        zm,eval_functionalPolynomial,val,Pi.smul_apply,smul_eq_mul]
  | right j =>
    cases j using Fin.addCases (m:=7) (n:=3) <;>
      simp only [coordinates,extendVec,Fin.append_left,Fin.append_right,eval_X,zv,ze]

private theorem support :
    ∃ b, ∀ (k : Type) [Field k] (L : Vec k 7 →ₗ[k] Vec k 3),
      ∃ T : Set (Vec (Alg k) (10+10)), complexity T b ∧ codimAtLeast T 2 ∧
        ∀ (d v : Vec k 7) (p η : Vec k 3), (∃ μ : k, p=μ • L v) →
          geomGrid T (Fin.append (Fin.append d p) (Fin.append v η)) := by
  obtain ⟨b,bounds⟩ := parametrizedImage_complexity 17 1 20 18 2
  refine ⟨b,?_⟩
  intro k _ L
  let ι := algebraMap k (Alg k)
  let P := coordinates (L.toMatrix'.map ι)
  let T := parametrizedImage (a:=1) (Set.univ : Set (Vec (Alg k) 17)) P
  let chart : Chart (Alg k) 17 := ⟨[],[]⟩
  have cx : complexity (Set.univ : Set (Vec (Alg k) 17)) 18 :=
    ⟨by decide,[chart],by simp,by simp [chart,Chart.bounded],by simp [chart,Chart.carrier]⟩
  have dim := parametrizedImage_dimension (a:=1) (Set.univ : Set (Vec (Alg k) 17)) P
  refine ⟨T,bounds (Alg k) _ P cx (degrees _),Or.inr ⟨by decide,dim.trans (by rw [affineDim_univ]; norm_num)⟩,?_⟩
  rintro d v p η ⟨μ,rfl⟩
  exact image_mem ι L d v η μ

/-- The exceptional rank-four system in a ground-field normal chart has
rows (5,0) and (6,2), including both original masked endpoints. The
larger row lies on the image (d,v,η,μ) ↦ ((d,μ L(v)),(v,η)). -/
theorem fitsFifth_of_marked_factor :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] (F : Poly k 10) (M : Mat k 7), M.IsSymm → M.rank = 4 →
      ∀ (B : Fin 7 → Poly k 3) (L : Vec k 7 →ₗ[k] Vec k 3) (l : Dual k (Vec k 3)), l ≠ 0 →
      (∀ x, L (M *ᵥ x) = 0) → (∀ t, L (quadricZeroCentreOutputs B t)=l t • t) →
      ∀ (C : Vec k 3 → k), (∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (O : Set (Vec k 3)), (∀ t ∈ O, l t ≠ 0) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ringChar k ≠ 2 →
      fitsFifth (fun z : Vec k (10+10) ↦ quadricRegularCentreScalarPiece F O ψ
        (front (m:=7) (n:=3) (front (m:=10) (n:=10) z)) (front (m:=7) (n:=3) (back (m:=10) (n:=10) z))
        (back (m:=7) (n:=3) (front (m:=10) (n:=10) z)) (back (m:=7) (n:=3) (back (m:=10) (n:=10) z))) 3 b := by
  obtain ⟨b,bound⟩ := support
  let B₀ := max b 21
  refine ⟨B₀,?_⟩
  intro k _ _ F M sym rk B L l nl kill output C model O marked ψ nt odd
  obtain ⟨T,cx,cd,mem⟩ := bound k L
  let rows : List (ℝ × ℕ) := [(5,0),(6,2)]
  let U (a : ℝ×ℕ) : Set (Vec (Alg k) 20) := if a.2=0 then Set.univ else T
  let whole : Chart (Alg k) 20 := ⟨[],[]⟩
  have first : complexity (Set.univ : Set (Vec (Alg k) 20)) 21 :=
    ⟨by decide,[whole],by simp,by simp [whole,Chart.bounded],by simp [whole,Chart.carrier]⟩
  refine ⟨rows,by simp [rows,B₀],?_,U,?_,?_⟩
  · intro a ha; rcases (by simpa [rows] using ha : a=(5,0) ∨ a=(6,2)) with rfl|rfl <;> norm_num
  · intro a ha; rcases (by simpa [rows] using ha : a=(5,0) ∨ a=(6,2)) with rfl|rfl
    · exact ⟨first.enlarge (le_max_right ..),Or.inr ⟨by decide,by simp [U,affineDim_univ]⟩⟩
    · exact ⟨cx.enlarge (le_max_left ..),cd⟩
  · intro z
    let d : Vec k 7 := front (m:=7) (n:=3) (front (m:=10) (n:=10) z)
    let p : Vec k 3 := back (m:=7) (n:=3) (front (m:=10) (n:=10) z)
    let v : Vec k 7 := front (m:=7) (n:=3) (back (m:=10) (n:=10) z)
    let η : Vec k 3 := back (m:=7) (n:=3) (back (m:=10) (n:=10) z)
    have h := original_sum F M sym rk B L l nl kill output C model O marked ψ nt odd d v p η
    let q := residueSize k
    have qp : 1≤q := by
      change (1:ℝ) ≤ (Fintype.card k:ℝ)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero (α:=k))
    change ‖quadricRegularCentreScalarPiece F O ψ d v p η‖ ≤ 2*q^5 + if ∃ μ : k, p=μ • L v then q^6 else 0 at h
    by_cases hit : ∃ μ : k, p=μ • L v
    · have keep := mem d v p η hit
      have rep : Fin.append (Fin.append d p) (Fin.append v η) = z := by
        have part {m n : ℕ} (x : Vec k (m+n)) : Fin.append (front (m:=m) x) (back (m:=m) x)=x :=
          Fin.append_castAdd_natAdd
        exact (congrArg₂ Fin.append (part (m:=7) (n:=3) (front (m:=10) (n:=10) z)) (part (m:=7) (n:=3) (back (m:=10) (n:=10) z))).trans (part (m:=10) (n:=10) z)
      refine ⟨(6,2),by simp [rows],rep ▸ keep,?_⟩
      change ‖quadricRegularCentreScalarPiece F O ψ d v p η‖ ≤ 3*q^(6:ℝ)
      rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      have small : q^5≤q^6 := pow_le_pow_right₀ qp (by decide)
      rw [ite_eq_left hit] at h; linarith
    · refine ⟨(5,0),by simp [rows],Set.mem_univ _,?_⟩
      change ‖quadricRegularCentreScalarPiece F O ψ d v p η‖ ≤ 3*q^(5:ℝ)
      rw [show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
      rw [ite_eq_right hit,add_zero] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end DimensionGrowth.QuadricRegularFactor
