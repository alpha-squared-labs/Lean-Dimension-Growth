/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputQuadraticAxisProjective
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisDescent
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeSingularLifts
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual

/-! After the simple-root and quadratic-axis estimates, the only remaining
six-output presentations lift every rank-one direction to a singular point. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k]

/-- All nonzero rank-one directions of the zero-axis model have a
singular lift in the free coordinates. -/
def sixOutputSingularAxisSystem (M : NormalForms k 4 6) : Prop :=
  sixOutputZeroAxisSystem M ∧ ∀ p≠0,M.mapValue p=0 → (jacobian M.outputs p).rank=1 →
    ∃ a : Vec k 6,(jacobian M.outputs p)ᵀ *ᵥ a+gradientAt M.residual p=0

/-- On a rank-one ray, the common-zero plane and one off-base resonant
vector span the whole three-dimensional Jacobian kernel. -/
theorem sixOutput_resonantAxis_annihilates [IsAlgClosed k] [NeZero (2:k)]
    (M : NormalForms k 4 6) (zero : sixOutputZeroAxisSystem M) (notSimple : ¬sixOutputSimpleAxisSystem M)
    (p : Vec k 4) (np : p≠0) (hp : M.mapValue p=0) (rank : (jacobian M.outputs p).rank=1)
    (resonance : ∃ x,jacobian M.outputs p *ᵥ x=0 ∧ x ⬝ᵥ gradientAt M.residual p=0 ∧ M.mapValue x≠0) :
    ∀ x,jacobian M.outputs p *ᵥ x=0 → x ⬝ᵥ gradientAt M.residual p=0 := by
  obtain ⟨V,dim,fibre⟩ := normalForms_singleLine_zeroFiber M zero.1
  have base (x : Vec k 4) : M.mapValue x=0 ↔ x∈V := Set.ext_iff.mp fibre x
  let J := (jacobian M.outputs p).mulVecLin
  let f := dotProductEquiv k (Fin 4) (gradientAt M.residual p)
  have orth (x) : x∈f.ker ↔ x ⬝ᵥ gradientAt M.residual p=0 := by
    change gradientAt M.residual p ⬝ᵥ x=0 ↔ _
    rw [dotProduct_comm]
  have incl : V≤J.ker⊓f.ker := by
    intro x hx
    have van := (base x).mpr hx
    have sum := (base (x+p)).mpr (V.add_mem hx ((base p).mp hp))
    rw [M.axis_value_add x p hp,van,zero_add] at sum
    refine ⟨sum,(orth x).mpr ?_⟩
    by_contra nz
    exact notSimple ⟨zero.1,zero.2.1,zero.2.2.1,p,np,hp,rank,zero.2.2.2.2.2 p np hp rank,x,van,nz⟩
  obtain ⟨x,jx,fx,nx⟩ := resonance
  have inBoth : x∈J.ker⊓f.ker := ⟨jx,(orth x).mpr fx⟩
  have strict : V<J.ker⊓f.ker := lt_of_le_of_ne incl (fun eq ↦ nx ((base x).mpr (eq ▸ inBoth)))
  have lo := Submodule.finrank_lt_finrank_of_lt strict
  have rk := J.finrank_range_add_finrank_ker
  rw [show finrank k J.range=1 from (finrank_range_mulVecLin _).trans rank,finrank_fin_fun] at rk
  have three : finrank k J.ker=3 := by omega
  have ful : J.ker⊓f.ker=J.ker := by
    apply Submodule.eq_of_le_of_finrank_le inf_le_left
    rw [three]
    rw [dim] at lo
    exact lo
  intro v hv
  exact (orth v).mp ((ful ▸ (inf_le_right : J.ker⊓f.ker≤f.ker)) hv)

private theorem singularAxis_coefficients (A : Matrix (Fin 6) (Fin 4) k) (v : Vec k 4)
    (flat : ∀ x,A *ᵥ x=0 → x ⬝ᵥ v=0) : ∃ a : Vec k 6,Aᵀ *ᵥ a+v=0 := by
  let f := dotProductEquiv k (Fin 4) (-v)
  have mem : f∈A.mulVecLin.ker.dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro x hx
    change (-v) ⬝ᵥ x=0
    rw [neg_dotProduct,dotProduct_comm,flat x hx,neg_zero]
  rw [←LinearMap.range_dualMap_eq_dualAnnihilator_ker] at mem
  obtain ⟨h,hh⟩ := mem
  obtain ⟨a,ha⟩ := (dotProductEquiv k (Fin 6)).surjective h
  have read (x : Vec k 4) : a ⬝ᵥ (A *ᵥ x)=(-v) ⬝ᵥ x := by
    rw [←ha] at hh
    exact LinearMap.congr_fun hh x
  have vec : Aᵀ *ᵥ a= -v := by
    funext i
    have test := read (Pi.single i 1)
    rwa [dotProduct_mulVec,←mulVec_transpose,dotProduct_single_one,dotProduct_single_one] at test
  exact ⟨a,vec ▸ neg_add_cancel v⟩

/-- Outside the simple-root family the resonant zero-axis family has an
actual lift at every marked point. No descent of the free plane is needed. -/
theorem sixOutput_singularAxis_of_resonance [IsAlgClosed k] [NeZero (2:k)] (M : NormalForms k 4 6)
    (zero : sixOutputZeroAxisSystem M) (notSimple : ¬sixOutputSimpleAxisSystem M)
    (resonance : ∀ p≠0,M.mapValue p=0 → (jacobian M.outputs p).rank=1 →
      ∃ x,jacobian M.outputs p *ᵥ x=0 ∧ x ⬝ᵥ gradientAt M.residual p=0 ∧ M.mapValue x≠0) :
    sixOutputSingularAxisSystem M :=
  ⟨zero,fun p np hp rank ↦ singularAxis_coefficients _ _
    (sixOutput_resonantAxis_annihilates M zero notSimple p np hp rank (resonance p np hp rank))⟩

/-- Each lift is a nonzero singular vector of the original polynomial in
its actual ambient coordinates, including presentations with a vertex. -/
theorem sixOutput_singularAxis_lift [Infinite k] {n : ℕ} (F : Poly k n) (M : NormalForms k 4 6)
    (L : Vec k n →ₗ[k] Vec k 6 × Vec k 4) (onto : Function.Surjective L)
    (form : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (shape : sixOutputSingularAxisSystem M) (p : Vec k 4) (np : p≠0)
    (hp : M.mapValue p=0) (rank : (jacobian M.outputs p).rank=1) :
    ∃ x : Vec k n,x≠0 ∧ (L x).2=p ∧ x∈singularCone F := by
  obtain ⟨a,coeff⟩ := shape.2 p np hp rank
  obtain ⟨x,coord⟩ := onto (a,p)
  have xx : (L x).2=p := congrArg Prod.snd coord
  have nz : x≠0 := fun hz ↦ np (by simpa only [hz,map_zero,Prod.snd_zero] using xx.symm)
  have val : eval x F=0 := by
    rw [form,coord]
    change dot a (M.mapValue p)+eval p M.residual=0
    rw [hp,show dot a 0=0 from dotProduct_zero _,zero_add,shape.1.2.2.2.2.2 p np hp rank]
  refine ⟨x,nz,xx,val,fun i ↦ ?_⟩
  let v : Vec k n := Pi.single i 1
  have read := normalModel_basePolar M L form x v (xx ▸ hp)
  simp only [eval_polar_eq_dot_gradient,coord] at read
  have row (j : Fin 6) : dot (L v).2 (gradientAt (M.outputs j) p)=(jacobian M.outputs p *ᵥ (L v).2) j :=
    dotProduct_comm .. 
  simp only [row] at read
  have h : v ⬝ᵥ gradientAt F x=(L v).2 ⬝ᵥ ((jacobian M.outputs p)ᵀ *ᵥ a+gradientAt M.residual p) := by
    rw [dotProduct_add,dotProduct_transpose_mulVec]
    exact read
  rw [coeff,dotProduct_zero] at h
  change gradientAt F x i=0
  simpa [v] using h

/-- Once the simple-root family has its sharp estimate, the six-output
single-line bound at each original dimension is equivalent to the same
estimate for the singular lifts. -/
theorem sixOutput_singleLine_iff_singularAxis_of_simpleSharp
    (K : Type) [Field K] [NumberField K] (n : ℕ)
    (simpleSharp : sharp K n (fun F _ ↦ geomNormal F 4 6 sixOutputSimpleAxisSystem)) :
    sharp K n (fun F _ ↦ singleLineSmallFibreModel 6 F) ↔
      sharp K n (fun F _ ↦ geomNormal F 4 6 sixOutputSingularAxisSystem) := by
  constructor
  · intro all
    obtain ⟨a,pa,count⟩ := (sixOutput_singleLine_iff_zeroAxis_of_rows sixOutput_cubicAxis_rows K n).mp all
    exact ⟨a,pa,fun F geo B hb ⟨M,model,shape⟩ ↦ count F geo B hb ⟨M,model,shape.1⟩⟩
  · rintro ⟨a,pa,singular⟩
    apply (sixOutput_singleLine_iff_resonantAxis K n).mpr
    obtain ⟨b,_,simple⟩ := simpleSharp
    refine ⟨max a b,lt_max_of_lt_left pa,?_⟩
    rintro F geo B high ⟨M,model,zero,resonant⟩
    by_cases marked : sixOutputSimpleAxisSystem M
    · exact (simple F geo B high ⟨M,model,marked⟩).weaken
        (mul_le_mul_of_nonneg_right (le_max_right a b) (by positivity))
    exact (singular F geo B high ⟨M,model,sixOutput_singularAxis_of_resonance M zero marked resonant⟩).weaken
      (mul_le_mul_of_nonneg_right (le_max_left a b) (by positivity))

end DimensionGrowth
