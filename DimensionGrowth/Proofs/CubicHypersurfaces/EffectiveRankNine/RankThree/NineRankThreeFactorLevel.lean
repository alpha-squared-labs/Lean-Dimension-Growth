/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddGeometricLevel
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularFactorCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! On a regular zero level of the full common-factor system, the
compatible plane is cut out by the product of the factor and y. The
odd Gauss character saves a half power over the plane's point count. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricRegularFactor

theorem commonFactor_output_surjective {k : Type} [Field k] {N : ℕ}
    (B : Fin N → Poly k 3)
    (l : Dual k (Vec k 3)) (nl : l≠0) (L : Vec k N →ₗ[k] Vec k 3)
    (out : ∀ t,L (quadricZeroCentreOutputs B t)=l t • t) : Function.Surjective L := by
  have nz (t : Vec k 3) (live : l t≠0) : t∈L.range := by
    have h : l t • t∈L.range := ⟨_,out t⟩
    simpa [live] using L.range.smul_mem (l t)⁻¹ h
  obtain ⟨a,na⟩ := DFunLike.ne_iff.mp nl
  change l a≠0 at na
  apply LinearMap.range_eq_top.mp (eq_top_iff.mpr (fun t _ ↦ by
    by_cases live : l t≠0
    · exact nz t live
    · have next : l (t+a)≠0 := by simpa [map_add,not_ne_iff.mp live] using na
      simpa only [add_sub_cancel_right] using L.range.sub_mem (nz (t+a) next) (nz a na)))

theorem commonFactor_image_eq_ker {k : Type} [Field k] {N : ℕ}
    (M : Mat k N) (rank : M.rank+3=N) (B : Fin N → Poly k 3)
    (l : Dual k (Vec k 3)) (nl : l≠0) (L : Vec k N →ₗ[k] Vec k 3)
    (kill : ∀ x,L (M *ᵥ x)=0) (out : ∀ t,L (quadricZeroCentreOutputs B t)=l t • t) :
    M.mulVecLin.range=L.ker := by
  have surj := commonFactor_output_surjective B l nl L out
  have dim := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have incl : M.mulVecLin.range≤L.ker := by
    rintro t ⟨x,rfl⟩
    exact kill x
  apply Submodule.eq_of_le_of_finrank_eq incl
  rw [finrank_range_mulVecLin]
  have kerRank : finrank k L.ker+3=N := by simpa only [add_comm] using dim
  exact Nat.add_right_cancel (rank.trans kerRank.symm)

theorem rankThree_factorPlaneSum : ∃ (C : ℝ) (p₀ : ℕ),0<C ∧
    ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
    ∀ (F : Poly k 9) (M : Mat k 6),M.IsSymm → M.rank=3 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (c : Poly k 3),c.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun s ↦ eval s c) x t) →
    ∀ (l : Dual k (Vec k 3)) (L : Vec k 6 →ₗ[k] Vec k 3),(∃ z : Vec k 2,l (flagTailLift z)≠0) →
    (∀ x,L (M *ᵥ x)=0) → (∀ t,L (quadricZeroCentreOutputs B t)=l t • t) →
    ∀ σ : k,σ≠0 → ∀ (v : Vec k 6),L v=0 → ∀ (η : Vec k 3) (u d : k) (ψ : AddChar k ℂ),ψ≠1 →
      ‖∑ t : Vec k 3,if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+d≠0) then quadricCentredRay F ψ σ v η t else 0‖≤
        C*residueSize k^(6:ℕ) := by
  obtain ⟨C,p,pos,rows⟩ := quadricOdd_geometricLevelSum_onRegularNormals 6
  refine ⟨C,p,pos,?_⟩
  intro k _ _ char F M sym rank B bh c ch model l L ⟨a,na⟩ kill out σ ns v zv η u d ψ nt
  have nl : l≠0 := fun h ↦ na (DFunLike.congr_fun h _)
  have kernel := commonFactor_image_eq_ker M (by omega) B l nl L kill out
  let Q : Poly k 3 := functionalPolynomial l * X 0
  have qh : Q.IsHomogeneous 2 := (functionalPolynomial_hom l).mul (isHomogeneous_X _ _)
  have qv (x : Vec k 3) : eval x Q=l x*x 0 := by rw [show Q=_ from rfl,map_mul,eval_functionalPolynomial,eval_X]
  let α := algebraMap k (Alg k)
  let a₀ := flagTailLift a
  let b₀ : Vec k 3 := ![1,0,0]
  let g := extendVec α a₀
  let h := extendVec α b₀
  have g0 : g 0=0 := by simp [g,a₀,flagTailLift,extendVec]
  have qa (t : Vec k 3) : eval (extendVec α t) (geometric Q)=α (l t*t 0) :=
    (eval_map ..).trans ((eval₂_comp α t Q).symm.trans (congrArg α (qv t)))
  have iso : eval g (geometric Q)=0 := by rw [show g=extendVec α a₀ from rfl,qa];simp [a₀,flagTailLift]
  have smooth : eval (h+g) (geometric Q)≠eval h (geometric Q) := by
    have eq : h+g=extendVec α (b₀+a₀) := by funext i;exact (α.map_add _ _).symm
    rw [eq,show h=extendVec α b₀ from rfl,qa,qa]
    intro equal
    have hit := α.injective equal
    have az : a₀ 0=0 := by simp [a₀,flagTailLift]
    have bz : b₀ 0=1 := rfl
    have ab : (b₀+a₀) 0=1 := by simp only [Pi.add_apply,bz,az,add_zero]
    rw [ab,bz,mul_one,mul_one,map_add] at hit
    exact na (add_eq_left.mp hit)
  have compat (t : Vec k 3) (regular : t 0≠0) :
      v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range ↔ eval t Q=0 := by
    have nt : t≠0 := fun e ↦ regular (congrFun e 0)
    rw [kernel,LinearMap.mem_ker,map_add,map_smul,zv,zero_add,out,smul_smul,smul_eq_zero,mul_eq_zero,qv,mul_eq_zero]
    simp [ns,nt,regular]
  have bounded := rows k char F M sym (rank ▸ by decide) B bh c ch model Q qh g h g0 iso smooth
    σ ns v η u d 0 compat ψ nt
  rw [rank] at bounded
  norm_num at bounded
  simpa only [←Real.rpow_natCast] using bounded

end DimensionGrowth.QuadricRegularFactor
