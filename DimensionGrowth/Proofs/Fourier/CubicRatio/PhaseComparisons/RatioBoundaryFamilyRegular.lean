/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioConstructibleBoundaryExample
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineLinearRankStrata
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! Boundedness and the original fibres of the constructible ratio example. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.RatioBoundaryExample
variable {K : Type} [Field K]

private theorem chartBound {m : ℕ} (i j : Fin m) (P : List (Poly K m)) :
    ∃ b, complexity {z : Vec K m | (z i≠0 ∧ (z j≠0 ∨ z i=1)) ∧ ∀ q ∈ P, eval z q=0} b := by
  let A : Chart K m := ⟨P,[X i,X j]⟩
  let B : Chart K m := ⟨(X i-1)::P,[X i]⟩
  obtain ⟨a,ha⟩ := A.exists_bound
  obtain ⟨b,hb⟩ := B.exists_bound
  have eq : {z : Vec K m | (z i≠0 ∧ (z j≠0 ∨ z i=1)) ∧ ∀ q ∈ P, eval z q=0} = A.carrier ∪ B.carrier := by
    ext z
    simp [A,B,Chart.carrier,sub_eq_zero]
    tauto
  rw [eq]
  exact ⟨_,complexity_union_add (Chart.complexity_carrier ha) (Chart.complexity_carrier hb)⟩

/-- The denominator of the phase is the original parameter v, everywhere
nonzero on the declared domain. The joint domain and both graphs have
finite complexity. -/
theorem familyBounded (k : Type) [Field k] : ∃ b, (family k).bounded b := by
  let K := Alg k
  let W := joint (family k).domain
  let f (z : Vec K 3) := z 1 + ((z 0)⁻¹-1)*z 2
  let P : Poly K 3 := X 0 * X 1 + (1-X 0)*X 2
  have hw (z : Vec K 3) : z ∈ W ↔ z 0≠0 ∧ (z 1≠0 ∨ z 0=1) := Iff.rfl
  have hf (z : Vec K 3) (nz : z 0≠0) : f z * z 0 = eval z P := by
    simp [f,P]
    field_simp
  obtain ⟨m,hm⟩ := chartBound (0:Fin 3) 1 ([] : List (Poly K 3))
  have domain : W={z : Vec K 3 | (z 0≠0 ∧ (z 1≠0 ∨ z 0=1)) ∧ ∀ p ∈ ([] : List (Poly K 3)), eval z p=0} := by
    ext z; change (z ∈ W) ↔ (_ ∧ _)
    simp [hw]
  let N : Poly K 4 := X 3*X 0-(X 0*X 1+(1-X 0)*X 2)
  obtain ⟨a,ha⟩ := chartBound (0:Fin 4) 1 [N]
  obtain ⟨b,hb⟩ := chartBound (0:Fin 4) 1 [(X 3-1 : Poly K 4)]
  have val : functionGraph W f = {z : Vec K 4 | (z 0≠0 ∧ (z 1≠0 ∨ z 0=1)) ∧ ∀ p ∈ [N],eval z p=0} := by
    ext z
    change (_ ∧ z 3=f ![z 0,z 1,z 2]) ↔ _
    simp only [List.mem_singleton,forall_eq,N,map_sub,map_mul,map_add,map_one,eval_X,sub_eq_zero]
    apply and_congr_right
    intro hz
    have base := hf ![z 0,z 1,z 2] hz.1
    change f ![z 0,z 1,z 2] * z 0 = _ at base
    have formula : f ![z 0,z 1,z 2] * z 0 = z 0*z 1+(1-z 0)*z 2 := by simpa [P] using base
    rw [←formula]
    exact (mul_left_inj' hz.1).symm
  have unit : functionGraph W (fun _ ↦ (1:K)) = {z : Vec K 4 | (z 0≠0 ∧ (z 1≠0 ∨ z 0=1)) ∧ ∀ p ∈ [(X 3-1 : Poly K 4)],eval z p=0} := by
    ext z
    change (_ ∧ z 3=1) ↔ _
    simp [sub_eq_zero]
    rfl
  refine ⟨m+a+b,?_,?_,?_,?_,?_,fun _ _ ↦ one_ne_zero⟩
  · change complexity W _
    rw [domain]
    exact hm.enlarge (by omega)
  · change complexity (functionGraph W f) _
    rw [val]
    exact ha.enlarge (by omega)
  · change complexity (functionGraph W (fun _ ↦ (1:K))) _
    rw [unit]
    exact hb.enlarge (by omega)
  · change regOn W f
    intro x hx
    exact ⟨P,X 0,by simpa using (hw x).mp hx |>.1,fun y hy _ ↦ by simpa only [eval_X] using hf y ((hw y).mp hy).1⟩
  · change regOn W (fun _ ↦ (1:K))
    intro x _
    exact ⟨1,1,by simp,fun _ _ _ ↦ by simp⟩


/-- In every degree, the exceptional original fibre has zero rank in the
prescribed common geometric realization. The affine line appearing in the
total canonical remainder has a rank-one compact group in degree two. -/
theorem exceptionalFibreRanks {k : Type} [Field k] [Fintype k] (base : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ) (odd : ringChar k ≠ 2)
    (ψ : AddChar k ℂ) (nt : ψ≠1) :
    (∀ i, (base.withGeometricRanks ι).rank (family k) ψ ![1] i=0) ∧
    (base.withGeometricRanks ι).rank
      (geometricPolynomialPhase Set.univ (C (1:Alg k) : Poly (Alg k) 1)) ψ 0 2=1 := by
  constructor
  · intro i
    let w : Vec (Alg k) 2 := ![1,0]
    have nz : w≠0 := fun h ↦ one_ne_zero (congrFun h 0)
    rw [Fourier.geometricRanks_affineLinearFibre base ι _ _ w 0 (exceptionalFibre k).1
      (fun x ↦ by simp [(exceptionalFibre k).2,w,dot,Fin.sum_univ_two]) (fun _ ↦ rfl) odd ψ nt i]
    simp [nz]
  · simpa using Fourier.geometricRanks_constantPhase (m:=1) base odd (1:Alg k) 2 ι ψ

end DimensionGrowth.RatioBoundaryExample
