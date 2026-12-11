/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFourKernelMotion
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars

/-! If the radical is contained in the kernel of the single nonsingular
binary output, the original cubic has a geometric rank-eight Hessian. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}

/-- Three translated maximal-rank centres force repetition of a smooth
binary root. Its original polar contradicts the kernel-motion identity.
The cubic and all Hessians are in the original ambient coordinates. -/
theorem rankFourHessian_of_radicalInOutputKernel {F : Poly k n} (hom : F.IsHomogeneous 3) (essential : effective F=8)
    {A E S H : Submodule k (Vec k n)} (flag : normalFlag F A S H 4) (width : finrank k S+3=n)
    (binary : oneBinaryOutput F E S H) (radical : A ≤ E) : ∃ x, 8 ≤ (hessian F x).rank := by
  by_contra! maximum
  obtain ⟨es,_,_,L,φ,Q,onto,nonzero,sym,det,ker,outputKer,output⟩ := binary
  obtain ⟨_,_,_,_,_,_,_,rank⟩ := flag.2.2.2
  let V := (Fintype.linearCombination k fun i ↦ pderiv i F).ker
  have dim : effective F+finrank k V=n := (vertex_kernel_rank F).2
  obtain ⟨a,ha,nz⟩ : ∃ a ∈ A, polar F a ≠ 0 := by
    by_contra! vanish
    have lower : finrank k A ≤ finrank k V := Submodule.finrank_mono (show A ≤ V from fun t ht ↦ vanish t ht)
    omega
  have qa (z) : z ⬝ᵥ hessian F a *ᵥ z=2*eval z (polar F a) := by
    rw [← cubicHessianMap_apply hom]; exact (quadricHessian_spec (cubicPolar_homogeneous hom a)).2.2 z
  have zero (z) (hz : z ∈ H) : z ⬝ᵥ hessian F a *ᵥ z=0 := by
    rw [qa,output ⟨a,flag.1 ha⟩ ⟨z,hz⟩,(outputKer ⟨a,flag.1 ha⟩).mpr (radical ha),zero_mul,mul_zero]
  obtain ⟨s,hs⟩ : ∃ s : S, φ s ≠ 0 := by by_contra! all; exact nonzero (LinearMap.ext all)
  let scale (i : Fin 3) : k := i.val
  let u (i) := scale i • s.val
  obtain ⟨x,good⟩ := translated_maximalHessians F (polar F a) nz u
  let p (i) := x+u i
  have atP (i) : p i ⬝ᵥ hessian F a *ᵥ p i ≠ 0 := (qa _).symm ▸ (mul_ne_zero (by norm_num) (good i).1)
  have points (i) : ∃ v ∈ H, v ∉ S ∧ hessian F (p i) *ᵥ v=0 ∧ v ∈ singularCone F :=
    rankFour_activeKernel_boundary hom flag width ha zero (atP i) (Nat.le_of_lt_succ (maximum _)) (good i).2
  choose v vH vS hess sing using points
  let z (i) := L ⟨v i,vH i⟩
  have nonzeroZ (i) : z i ≠ 0 := fun h ↦ vS i ((ker ⟨v i,vH i⟩).mp h)
  have iso (i) : quad Q (z i)=0 := by
    have van := output s ⟨v i,vH i⟩
    rw [eval_polar_eq_dot_gradient,show gradientAt F (v i)=0 from funext (sing i).2] at van
    change s.val ⬝ᵥ (0 : Vec k n)=φ s*quad Q (z i) at van
    rw [dotProduct_zero] at van
    exact (mul_eq_zero.mp van.symm).resolve_left hs
  obtain ⟨i,j,ij,b,nb,eq⟩ := binaryIsotropic_repeatedLine Q sym det z nonzeroZ iso
  let c := scale j - scale i
  have nc : c ≠ 0 := by
    intro vanish
    apply ij
    apply Fin.ext
    have h : (j.val : k)=(i.val : k) := sub_eq_zero.mp vanish
    exact_mod_cast h.symm
  have motion : p j=p i+c • s.val := by
    dsimp only [p,u,c]; rw [sub_smul]; abel
  let w := b • v j
  have same : w-v i ∈ S := by
    apply (ker (b • (⟨v j,vH j⟩ : H)-⟨v i,vH i⟩)).mp
    rw [map_sub,map_smul,show b • L ⟨v j,vH j⟩=L ⟨v i,vH i⟩ from eq,sub_self]
  have kw : hessian F (p j) *ᵥ w=0 := by dsimp only [w]; rw [Matrix.mulVec_smul,hess,smul_zero]
  have dead := rankFour_repeatedKernelClass hom flag ha (fun hx ↦ atP i (zero _ hx)) (atP i)
    (Nat.le_of_lt_succ (maximum _)) s.property nc motion (vH i) same (hess i) kw
  have qt : Q *ᵥ z i=0 := dotProduct_eq_zero _ fun t ↦ by
    obtain ⟨h,rfl⟩ := onto t
    have pair := binaryOutput_polarPair hom L φ Q sym output s h ⟨v i,vH i⟩
    rw [cubicHessian_mul_swap hom s.val (v i),dead,dotProduct_zero] at pair
    exact (dotProduct_comm _ _).trans ((mul_eq_zero.mp pair.symm).resolve_left (mul_ne_zero (by norm_num) hs))
  exact nonzeroZ i (Matrix.eq_zero_of_mulVec_eq_zero det qt)

end DimensionGrowth
