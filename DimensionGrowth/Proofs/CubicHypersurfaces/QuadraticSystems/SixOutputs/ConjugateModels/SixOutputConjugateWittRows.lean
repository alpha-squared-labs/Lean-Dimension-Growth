/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputConjugateWittTransfer
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputConjugateWittCharts
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums

/-! Transfer of the high nonopposite row from the split binary plane to
a binary plane with both diagonal entries nonzero over the very same finite field. -/
@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixOutputConjugate
variable {k : Type} [Field k]

private theorem polar_of_hyperbolic (t v : k) : hyperbolic k *ᵥ (![t,v]:Vec k 2)=![v,t] := by
  funext i;fin_cases i <;> simp [hyperbolic,mulVec,dotProduct,Fin.sum_univ_two]

private theorem quad_hyperbolic (t v : k) : quad (hyperbolic k) ![t,v]=2*t*v := by
  unfold quad;rw [polar_of_hyperbolic];simp [dot,Fin.sum_univ_two];ring

private theorem packed_map {E : Type} [Field E] (φ : k →+* E) (u : Vec k 16) (h w : Vec k 2) :
    extendVec φ (packed u h w)=packed (extendVec φ u) (extendVec φ h) (extendVec φ w) := by
  funext i;change Fin (16+(2+2)) at i;cases i using Fin.addCases with
  | left i => simp [packed,extendVec]
  | right i => cases i using Fin.addCases <;> simp [packed,extendVec,-Fin.natAdd_eq_addNat]

private theorem polar_map {E : Type} [Field E] (φ : k →+* E) (A : Mat k 2) (h : Vec k 2) :
    extendVec φ (A *ᵥ h)=(A.map φ) *ᵥ extendVec φ h := by
  funext i;simp [extendVec,mulVec,dotProduct,Fin.sum_univ_two]

private theorem quad_map {E : Type} [Field E] (φ : k →+* E) (A : Mat k 2) (h : Vec k 2) :
    quad (A.map φ) (extendVec φ h)=φ (quad A h) := by
  unfold quad;rw [←polar_map];simp [dot,extendVec,Fin.sum_univ_two]

/-- Every support of the split high row yields one of the same codimension
for a matrix with two nonzero diagonal entries. Both the additive loss and the new complexity
are uniform in the matrix, field, cubic and twists. -/
theorem high_row_transfer (b : ℕ) :
    ∃ (B : ℕ) (D : ℝ),0<D ∧ ∀ (k : Type) [Field k] [Fintype k]
      (M : SixPolarBinaryModel k), (∀ i,M.mixed i=0) → (∀ i,M.matrix i i≠0) →
      ∀ S : Set (Vec (Alg k) 20),complexity S b → codimAtLeast S 8 →
      ∃ T : Set (Vec (Alg k) 20),complexity T B ∧ codimAtLeast T 8 ∧
        ∀ (ψ : AddChar k ℂ),ψ≠1 → ringChar k≠2 → ∀ C : ℝ,0≤C →
          (∀ p l v d h w,¬geomGrid S (pack p l v d h w) →
            ‖trace (splitModel M) ψ p l v d h w‖≤C*residueSize k^6*Real.sqrt (residueSize k)) →
          ∀ p l v d h w,¬geomGrid T (pack p l v d h w) →
            ‖trace M ψ p l v d h w‖≤(D+C)*residueSize k^6*Real.sqrt (residueSize k) := by
  obtain ⟨B,charts⟩ := chartImage_bounds b
  obtain ⟨D,pos,error⟩ := SixPolarBinaryModel.comparison_error
  obtain ⟨R,_,regular⟩ := SixPolarBinaryModel.regularTransform_dimension 2
  refine ⟨b+B+B,max D R,pos.trans_le (le_max_left ..),?_⟩
  intro k _ _ M mixed diagonals S cx cod
  let φ := algebraMap k (Alg k)
  let A := M.matrix
  have sdim : dimAtMost S 12 := by
    rcases cod with empty|⟨_,dim⟩
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le _ dim
  have ch (f : Bool) := charts (Alg k) (A.map φ) f S (by
    cases f
    · exact (map_ne_zero φ).mpr (diagonals 1)
    · exact (map_ne_zero φ).mpr (diagonals 0)) cx
  let T := (S∪chartImage (A.map φ) false S)∪chartImage (A.map φ) true S
  have tc : complexity T (b+B+B) := complexity_union_add (complexity_union_add cx (ch false).1) (ch true).1
  have tcod (f : Bool) : codimAtLeast (chartImage (A.map φ) f S) 8 :=
    Or.inr ⟨by decide,affineDim_le_of_dimAtMost ((ch f).2 12 sdim)⟩
  refine ⟨T,tc,codimAtLeast_union (codimAtLeast_union cod (tcod false)) (tcod true),?_⟩
  intro ψ nt odd C cp small p l v d h w off
  let u := Fin.append (Fin.append p l) (Fin.append v d)
  let q := residueSize k
  have qp : 0≤q := Nat.cast_nonneg _
  have one : 1≤Real.sqrt q := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr Fintype.card_pos)
  have bound {Z Z' : ℂ} (diff : ‖Z-Z'‖≤D*q^6) (est : ‖Z'‖≤C*q^6*Real.sqrt q) :
      ‖Z‖≤(max D R+C)*q^6*Real.sqrt q := by
    have tri := norm_add_le (Z-Z') Z'
    rw [sub_add_cancel] at tri
    have work := mul_le_mul_of_nonneg_left one (mul_nonneg pos.le (pow_nonneg qp 6))
    have inc := mul_le_mul_of_nonneg_right (le_max_left D R) (mul_nonneg (pow_nonneg qp 6) (Real.sqrt_nonneg q))
    nlinarith only [tri,diff,est,work,inc]
  by_cases prop : ∃ s : k,w=s • (A *ᵥ h)
  swap
  · have van := M.zeroTransform_off_polarLine mixed h w (fun s eq ↦ prop ⟨s,eq⟩) ψ p l v d
    have cap := regular k M ψ nt odd p l v d h w (fiveTernary_twoEndpoint_dimension M.ternary.geometricModel (by decide) _ _)
    rw [trace,van,add_zero];apply cap.trans
    change R*q^6≤(max D R+C)*q^6*Real.sqrt q
    have inc := mul_le_mul_of_nonneg_right (le_max_right D R) (pow_nonneg qp 6)
    have work := mul_le_mul_of_nonneg_left one (mul_nonneg (pos.trans_le (le_max_left D R)).le (pow_nonneg qp 6))
    nlinarith only [inc,work,mul_nonneg cp (mul_nonneg (pow_nonneg qp 6) (Real.sqrt_nonneg q))]
  obtain ⟨s,rfl⟩ := prop
  by_cases zero : h=0
  · subst h
    simp only [mulVec_zero,smul_zero] at off ⊢
    apply bound (error k M (hyperbolic k) hyperbolic_symm hyperbolic_unit 0 0 0 0 ψ p l v d nt odd ?_) _
    · apply M.zeroTransform_changeBinary mixed; all_goals simp [quad,dot]
    · exact small _ _ _ _ _ _ (fun bad ↦ off (Or.inl (Or.inl bad)))
  obtain ⟨f,t,y,nt',repr⟩ : ∃ (f : Bool) (t y : k),t≠0 ∧ h=binaryInput f t y := by
    by_cases hx : h 0=0
    · refine ⟨true,h 1,h 0,fun hy ↦ zero (funext fun i ↦ by fin_cases i <;> assumption),?_⟩
      funext i;fin_cases i <;> rfl
    · refine ⟨false,h 0,h 1,hx,?_⟩;funext i;fin_cases i <;> rfl
  let z := quad A h/(2*t)
  let h' : Vec k 2 := ![t,z]
  let w' := s • (hyperbolic k *ᵥ h')
  have nz2 := Ring.two_ne_zero odd
  have matched : quad A h=2*t*z := ((div_eq_iff (mul_ne_zero nz2 nt')).mp (rfl : quad A h/(2*t)=z)).trans (by ring)
  have zmem : ¬geomGrid S (packed u h' w') := by
    intro bad;apply off
    change extendVec φ (packed u h (s • (A *ᵥ h)))∈T
    rw [packed_map]
    have pval : extendVec φ h=binaryInput f (φ t) (φ y) := by rw [repr];cases f <;> funext i <;> fin_cases i <;> rfl
    have wval : extendVec φ (s • (A *ᵥ h))=φ s • ((A.map φ) *ᵥ extendVec φ h) := by rw [←polar_map];funext i;exact map_mul φ _ _
    rw [wval,pval]
    have lift : packed (extendVec φ u) (![φ t,φ z]) (![φ s*φ z,φ s*φ t])∈S := by
      change extendVec φ (packed u h' w')∈S at bad
      rw [packed_map] at bad
      have we : extendVec φ w'=![φ s*φ z,φ s*φ t] := by
        change extendVec φ (s • (hyperbolic k *ᵥ ![t,z]))=_
        rw [polar_of_hyperbolic];funext i;fin_cases i <;> exact map_mul φ _ _
      simpa only [we,show extendVec φ h'=![φ t,φ z] from funext fun i ↦ by fin_cases i <;> rfl] using bad
    have on := chartImage_mem (A.map φ) f S (extendVec φ u) (φ t) (φ z) (φ y) (φ s) ((map_ne_zero φ).mpr nt')
      (by rw [←pval,quad_map,matched];simp only [map_mul,map_ofNat]) lift
    cases f
    · exact Or.inl (Or.inr on)
    · exact Or.inr on
  have eq := M.zeroTransform_changeBinary_parallel mixed (hyperbolic k) hyperbolic_symm hyperbolic_unit h h' s zero
    (fun nil ↦ nt' (congrFun nil 0)) (matched.trans (quad_hyperbolic t z).symm) ψ p l v d
  exact bound (error k M _ _ _ h _ h' w' ψ p l v d nt odd eq) (small p l v d h' w' zmem)

end DimensionGrowth.SixOutputConjugate
