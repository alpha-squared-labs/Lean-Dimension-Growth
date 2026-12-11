/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreRows
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicParameters
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane

/-! Normal-coordinate fibres at a regular centre in the quadric-span count in effective rank at least ten.
A nonzero transverse radical direction gives a nonconstant ternary
equation for every nonopposite pair of scalars. -/

public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] {N : ℕ}

/-- A single transverse radical direction cuts the normal summation to at most
twice the number of points in an affine plane, for each pair of scalars. -/
theorem quadricRegularCentre_compatible_normal_card (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i,(B i).IsHomogeneous 2)
    (essential : quadricZeroCentreTangentEssential M B) (sing : M.rank<N)
    (d v : Vec k N) (p : Vec k 3) (b r : k) (den : b+r≠0) :
    {t : Vec k 3 | quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range}.ncard ≤
      2*(Fintype.card k)^2 := by
  classical
  have dims := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at dims
  have nonbot : M.mulVecLin.ker≠⊥ := by
    intro empty
    rw [empty,finrank_bot] at dims
    omega
  obtain ⟨z,hz,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonbot
  let Q : Poly k 3 := ∑ i,MvPolynomial.C (z i)*B i
  have hQ : Q.IsHomogeneous 2 := IsHomogeneous.sum _ _ _ fun i _ ↦ (hom i).C_mul _
  have value (t : Vec k 3) : eval t Q = z ⬝ᵥ quadricZeroCentreOutputs B t := by
    simp only [Q,map_sum,map_mul,eval_C,dotProduct,quadricZeroCentreOutputs]
  obtain ⟨y,hy⟩ : ∃ y,eval y Q≠0 := by
    by_contra! allZero
    exact nz (essential z hz fun t ↦ (value t).symm.trans (allZero t))
  let w := z ⬝ᵥ v
  let P : Poly k 3 := MvPolynomial.C w + b • Q + r • affineTranslate p Q
  have valP (t : Vec k 3) : eval t P=w+b*eval t Q+r*eval (t+p) Q := by
    simp only [P,map_add,smul_eq_C_mul,map_mul,eval_C,affineTranslate_eval]
  have nonzero : P≠0 := by
    intro zero
    obtain ⟨J⟩ := quadraticPolar_exists hQ
    have identity (t : Vec k 3) : 2*w+b*J.form t t+r*J.form (t+p) (t+p)=0 := by
      have eq := valP t
      rw [zero,map_zero] at eq
      rw [J.diagonal,J.diagonal]
      linear_combination -2*eq
    have e₁ := identity y
    have e₂ := identity (-y)
    have e₀ := identity 0
    simp only [map_add,map_neg,map_zero,zero_add,LinearMap.add_apply,LinearMap.neg_apply,
      neg_neg] at e₁ e₂ e₀
    have zeroTop : 2*(b+r)*J.form y y=0 := by linear_combination e₁+e₂-2*e₀
    rw [J.diagonal] at zeroTop
    exact mul_ne_zero (mul_ne_zero (NeZero.ne _) den) (mul_ne_zero (NeZero.ne _) hy) zeroTop
  have degree : P.totalDegree≤2 := (totalDegree_add ..).trans (max_le
    ((totalDegree_add ..).trans (max_le (by simp) ((totalDegree_smul_le ..).trans hQ.totalDegree_le)))
    ((totalDegree_smul_le ..).trans ((affineTranslate_degree ..).le.trans hQ.totalDegree_le)))
  have kill (x : Vec k N) : z ⬝ᵥ M *ᵥ x=0 := by
    rw [sym.dotProduct_mulVec_comm (x:=z) (y:=x),show M *ᵥ z=0 from hz,dotProduct_zero]
  have subset : {t : Vec k 3 | quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range} ⊆
      {t | eval t P=0} := by
    intro t ⟨x,hx⟩
    have eq : z ⬝ᵥ quadricCentreFrequency M B d v t p b r = 0 := by
      rw [←hx]
      exact kill x
    simpa only [Set.mem_ofPred_eq,valP,value,w,quadricCentreFrequency,dotProduct_add,dotProduct_smul,
      smul_eq_mul,kill,mul_zero,add_zero] using eq
  exact (Set.ncard_le_ncard subset).trans ((finiteFieldPolynomial_zeroCard (n:=2) P nonzero).trans
    (Nat.mul_le_mul_right _ degree))

omit [NeZero (2:k)] in
/-- Sum the compatible-centre majorants over the original nonopposite scalar
pairs, retaining any saving from a lower-dimensional scalar stratum. -/
theorem quadricRegularCentre_bound_of_scalarFibreCards (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nontriv : ψ≠1) (odd : ringChar k≠2)
    (d v : Vec k N) (p l : Vec k 3) (K : k → k → ℝ) (pos : ∀ b r,0≤K b r)
    (cap : ∀ b r : k,b*r*(b+r)≠0 → ((Finset.univ.filter fun t : Vec k 3 ↦
      quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range).card:ℝ)≤K b r) :
    ‖quadricRegularCentreScalarPiece F O ψ d v p l‖≤
      (residueSize k)⁻¹^2*(∑ b : k,∑ r : k,K b r)*residueSize k^((N:ℝ)-M.rank/2) := by
  classical
  let q := residueSize k
  let α := (N:ℝ)-M.rank/2
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  let keep (b r : k) (t : Vec k 3) := t∈O ∧ t+p∈O ∧ b*r*(b+r)≠0 ∧ quadricCentreCoefficient t p b r≠0
  let term (b r : k) (t : Vec k 3) := if keep b r t
    then ∑ x : Vec k N,ψ (quadricCentrePhase M B C d v t p l b r x) else 0
  let good (b r : k) := Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range
  have slice (b r : k) : ‖∑ t : Vec k 3,term b r t‖≤K b r*q^α := by
    by_cases den : b*r*(b+r)=0
    · have van (t : Vec k 3) : term b r t=0 := ite_eq_right (fun on ↦ on.2.2.1 den)
      simp only [van,Finset.sum_const_zero,norm_zero]
      exact mul_nonneg (pos b r) (Real.rpow_nonneg qp.le _)
    have cardReal : ((good b r).card:ℝ)≤K b r := cap b r den
    calc
      _ ≤ ∑ t : Vec k 3,‖term b r t‖ := norm_sum_le ..
      _ ≤ ∑ t : Vec k 3,if t∈good b r then q^α else 0 := by
        apply Finset.sum_le_sum
        intro t _
        by_cases yes : keep b r t
        · obtain ⟨off,on⟩ := quadricRegularCentre_tangentSum ψ nontriv odd M sym B C d v t p l b r yes.2.2.2
          by_cases hit : quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range
          · simp only [term,yes,ite_true,good,Finset.mem_filter,Finset.mem_univ,true_and,hit,on hit]
            exact le_rfl
          · simp only [term,yes,ite_true,good,Finset.mem_filter,Finset.mem_univ,true_and,hit,ite_false,off hit,norm_zero,le_refl]
        · rw [show term b r t=0 from ite_eq_right yes,norm_zero]
          split_ifs <;> positivity
      _ = ((good b r).card:ℝ)*q^α := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right cardReal (Real.rpow_nonneg qp.le _)
  rw [quadricRegularCentreScalarPiece,quadricCentre_scalarPiece_fibres F M B C model O
    (fun t b r ↦ b*r*(b+r)≠0 ∧ quadricCentreCoefficient t p b r≠0) ψ d v p l,
    norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  convert_to q⁻¹^2*‖∑ b : k,∑ r : k,∑ t : Vec k 3,term b r t‖≤q⁻¹^2*(∑ b : k,∑ r : k,K b r)*q^α using 1
  · dsimp only [term,keep]
    congr! 7
  calc
    _ ≤ q⁻¹^2*(∑ b : k,∑ r : k,K b r*q^α) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine (norm_sum_le ..).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      exact (norm_sum_le ..).trans (Finset.sum_le_sum fun r _ ↦ slice b r)
    _ = _ := by simp only [←Finset.sum_mul,mul_assoc]

omit [NeZero (2:k)] in
/-- A bound on the number of compatible ternary centres at each scalar
pair multiplies the exact tangential Gauss amplitude. -/
theorem quadricRegularCentre_bound_of_fibreCard (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nontriv : ψ≠1) (odd : ringChar k≠2)
    (d v : Vec k N) (p l : Vec k 3) (K : ℝ) (pos : 0≤K)
    (cap : ∀ b r : k,b+r≠0 → ((Finset.univ.filter fun t : Vec k 3 ↦
      quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range).card:ℝ)≤K) :
    ‖quadricRegularCentreScalarPiece F O ψ d v p l‖≤K*residueSize k^((N:ℝ)-M.rank/2) := by
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have h := quadricRegularCentre_bound_of_scalarFibreCards F M sym B C model O ψ nontriv odd d v p l
    (fun _ _ ↦ K) (fun _ _ ↦ pos) (fun b r good ↦ cap b r (right_ne_zero_of_mul good))
  apply h.trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change q⁻¹^2*(q*(q*K))*q^_=K*q^_
  field_simp

/-- The regular part gains a full power of the residue-field size whenever
the transverse radical is nonzero and detected by the normal quadrics. -/
theorem quadricRegularCentre_radical_bound (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (B : Fin N → Poly k 3) (hom : ∀ i,(B i).IsHomogeneous 2)
    (essential : quadricZeroCentreTangentEssential M B) (sing : M.rank<N)
    (C : Vec k 3 → k) (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nontriv : ψ≠1) (odd : ringChar k≠2)
    (d v : Vec k N) (p l : Vec k 3) :
    ‖quadricRegularCentreScalarPiece F O ψ d v p l‖≤2*residueSize k^((N:ℝ)+2-M.rank/2) := by
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have bound := quadricRegularCentre_bound_of_fibreCard F M sym B C model O ψ nontriv odd d v p l (2*q^2) (by positivity)
    (fun b r den ↦ by
      have points := quadricRegularCentre_compatible_normal_card M sym B hom essential sing d v p b r den
      have cap : (Finset.univ.filter fun t : Vec k 3 ↦ quadricCentreFrequency M B d v t p b r∈M.mulVecLin.range).card≤
          2*(Fintype.card k)^2 := by
        simpa only [←Set.ncard_coe_finset,Finset.coe_filter,Finset.mem_univ,true_and] using points
      change _≤2*(Fintype.card k:ℝ)^2
      exact_mod_cast cap)
  convert bound using 1
  change 2*q^((N:ℝ)+2-M.rank/2)=2*q^2*q^((N:ℝ)-M.rank/2)
  rw [show (N:ℝ)+2-M.rank/2=2+((N:ℝ)-M.rank/2) by ring,Real.rpow_add qp,Real.rpow_two,mul_assoc]

/-- The gain from the radical gives an ambient fifth-scale row already for 3R ≥ N+13. -/
theorem quadricRegularCentre_radical_fitsFifth (F : Poly k (N+3)) (M : Mat k N) (sym : M.IsSymm)
    (high : N+13≤3*M.rank) (B : Fin N → Poly k 3) (hom : ∀ i,(B i).IsHomogeneous 2)
    (essential : quadricZeroCentreTangentEssential M B) (sing : M.rank<N) (C : Vec k 3 → k)
    (model : ∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nontriv : ψ≠1) (odd : ringChar k≠2) :
    fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
      quadricRegularCentreScalarPiece F O ψ (front (front z)) (front (back z)) (back (front z)) (back (back z)))
      2 ((N+3)+(N+3)+1) := by
  classical
  let row : ℝ × ℕ := ((N:ℝ)+2-M.rank/2,0)
  let n := N+3
  let H : Chart (Alg k) (n+n) := ⟨[],[]⟩
  refine ⟨[row],by simp,?_,fun _ ↦ Set.univ,?_,?_⟩
  · intro x hx
    obtain rfl : x=row := by simpa using hx
    have rank : (N:ℝ)+13≤3*M.rank := by exact_mod_cast high
    change 6*((N:ℝ)+2-M.rank/2)-(0:ℕ)≤5*((N+3:ℕ):ℝ)-16
    push_cast
    linarith
  · intro x hx
    obtain rfl : x=row := by simpa using hx
    exact ⟨⟨by omega,[H],by simp,by simp [H,Chart.bounded],by simp [H,Chart.carrier]⟩,
      Or.inr ⟨Nat.zero_le _,by simp [row,affineDim_univ]⟩⟩
  · intro z
    refine ⟨row,by simp,Set.mem_univ _,?_⟩
    exact quadricRegularCentre_radical_bound F M sym B hom essential sing C model O ψ nontriv odd
      (front (front (n:=N+3) z)) (front (back (m:=N+3) z)) (back (front (n:=N+3) z)) (back (back (m:=N+3) z))

end DimensionGrowth
