/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricRadicalLocalRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRegularSingleTransform
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.ResidueCubicQuotient
import Mathlib.Algebra.MvPolynomial.Eval

/-! The single transform of the centered indicator on the original
excision y ≠ 0 in the count for a large ternary quadratic block. The scalar-normalized transform is
uniform in the residual cubic and in all tangential frequencies. -/

public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The finite-field single transform with the mask used at both
endpoints in `Claim.largeTernaryBlock`, including zero frequency and odd block dimensions. -/
theorem largeTernary_singleTransform {k : Type} [Field k] [Fintype k] {m : ℕ}
    (F : Poly k (m+3)) (M : Mat k m) (symm : M.IsSymm) (nonsing : M.det ≠ 0)
    (B : Fin m → Poly k 3) (C : Vec k 3 → k)
    (model : ∀ x t, eval (Fin.append x t) F = t 0 * quad M x + dot (fun i ↦ eval t (B i)) x + C t)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) (l : Vec k (m+3)) :
    ‖singleFT ψ (centered F {x | (back (m:=m) (n:=3) x) 0 ≠ 0}) l‖ ≤ residueSize k^((m:ℝ)/2+3) := by
  classical
  let q := residueSize k
  have pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let slice (t : Vec k 3) : Poly k m := aeval (Fin.append X (fun i ↦ MvPolynomial.C (t i))) F
  have values (x : Vec k m) (t : Vec k 3) : eval x (slice t) = eval (Fin.append x t) F := by
    change aeval x (aeval _ F) = aeval (Fin.append x t) F
    rw [comp_aeval_apply]
    congr 2
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  have tail (x : Vec k m) (t : Vec k 3) : back (Fin.append x t) = t := funext (Fin.append_right x t)
  have each (t : Vec k 3) (det : t 0 ≠ 0) :
      ‖singleFT ψ (centered (slice t) Set.univ) (front l)‖ ≤ q^((m:ℝ)/2) := by
    apply centeredFT_of_phase_bounds ψ nt _ _ _ (Real.rpow_nonneg pos.le _)
    intro b nb
    let v := b • (fun i ↦ eval t (B i)) + front (n:=3) l
    have phase (x : Vec k m) : b * eval x (slice t) + dot (front l) x =
        ((b*t 0) * quad M x + dot v x) + b * C t := by
      rw [values,model]
      change _ = (b * t 0 * quad M x + (b • _ + _) ⬝ᵥ x) + _
      rw [add_dotProduct,smul_dotProduct,smul_eq_mul]
      change b * (t 0 * _ + _ + _) + _ = (b * t 0 * _ + (b * _ + _)) + _
      dsimp only [dot,dotProduct]
      ring
    simp only [phase,AddChar.map_add_eq_mul,← Finset.sum_mul,norm_mul,AddChar.norm_apply,mul_one]
    have gauss := nonsingularScaledQuadratic_norm ψ nt odd M symm ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nonsing)) (b*t 0) (mul_ne_zero nb det) v
    simpa only [phaseSum,Set.mem_univ,ite_true,AddChar.map_add_eq_mul] using gauss.le
  unfold singleFT
  rw [← (Fin.appendEquiv (α:=k) m 3).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply (norm_sum_le ..).trans
  have cutoff (t : Vec k 3) :
      ‖∑ x : Vec k m, centered F {z | (back (m:=m) (n:=3) z) 0 ≠ 0} (Fin.append x t) *
        ψ (dot l (Fin.append x t))‖ ≤ q^((m:ℝ)/2) := by
    by_cases det : t 0 = 0
    · simpa only [centered,Set.mem_ofPred_eq,tail,det,ne_self_iff_false,ite_false,zero_mul,
        Finset.sum_const_zero,norm_zero] using (Real.rpow_nonneg pos.le ((m:ℝ)/2))
    have mask (x : Vec k m) : centered F {z | (back (m:=m) (n:=3) z) 0 ≠ 0} (Fin.append x t) =
        centered (slice t) Set.univ x := by simp [centered,tail,det,values]
    have freq (x : Vec k m) : dot l (Fin.append x t) = dot (front l) x + dot (back l) t := by
      simp [dot,Fin.sum_univ_add,front,back]
    simp only [mask,freq,AddChar.map_add_eq_mul,← mul_assoc,← Finset.sum_mul,norm_mul,AddChar.norm_apply,mul_one]
    exact each t det
  apply (Finset.sum_le_sum fun t _ ↦ cutoff t).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Vec, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [Real.rpow_add pos]
  simp [q,residueSize,mul_comm]

private theorem tailRestriction_eq {k : Type} [Field k] {m : ℕ} (B : Fin m → Poly k 3) :
    (fun i ↦ eval₂Hom MvPolynomial.C (![0,X (0:Fin 2),X (1:Fin 2)] : Fin 3 → Poly k 2) (B i)) =
      quadricZeroCentreRestriction B := by
  have eq : (aeval (R:=k) (![0,X (0:Fin 2),X (1:Fin 2)] : Fin 3 → Poly k 2)) =
      linearPullback (flagTailLift (k:=k) (b:=2)) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [linearPullback,linForm,LinearMap.toMatrix',flagTailLift,Fin.sum_univ_two]
    change X 1=MvPolynomial.C ((Pi.single (0:Fin 2) 1 : Vec k 2) 1)*X 0+
      MvPolynomial.C ((Pi.single (1:Fin 2) 1 : Vec k 2) 1)*X 1
    simp
  exact funext fun i ↦ DFunLike.congr_fun eq (B i)

/-- The original residue-field presentation in `Claim.largeTernaryBlock` yields the same
binary polynomials as the zero-centre estimates, with a section and a
genuine polynomial identity on the full original ambient space. -/
theorem largeTernary_residueFrameWithBinary {k : Type} [Field k] [Fintype k] {n m : ℕ} {binary : Bool} {F : Poly k n}
    (size : 3≤Fintype.card k) (geo : geoForm 3 F) (rank : effective F=m+3) (shape : ternaryBlock F m binary) :
    ∃ (G : Poly k (m+3)) (L : Vec k n →ₗ[k] Vec k (m+3)) (J : Vec k (m+3) →ₗ[k] Vec k n)
      (M : Mat k m) (B : Fin m → Poly k 3) (C : Poly k 3),
      (∀ x,L (J x)=x) ∧ F=linearPullback L G ∧ geoForm 3 G ∧ effective G=m+3 ∧
      M.IsSymm ∧ M.det≠0 ∧ (∀ i,(B i).IsHomogeneous 2) ∧ C.IsHomogeneous 3 ∧
      2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) ∧
      (binary=true → ∀ i (t : Vec k 3),eval t (B i)=eval ![0,t 1,t 2] (B i)) ∧
      ∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B (fun z ↦ eval z C) x t := by
  obtain ⟨M,B,C,sym,det,bh,ch,ind,only,D,onto,value⟩ := shape
  let e := splitEndpointCoordinates k m 3
  let L := e.symm.toLinearMap.comp D
  have sur : Function.Surjective L := e.symm.surjective.comp onto
  obtain ⟨J,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have split (y) : L (J y)=y := DFunLike.congr_fun right y
  have pairs (y) : D (J y)=e y := (e.apply_symm_apply _).symm.trans (congrArg e (split y))
  let G := linearPullback J F
  have hom : G.IsHomogeneous 3 := homogeneous_linearPullback J geo.1
  have poly : F=linearPullback L G := by
    apply geo.1.funext_of_le_card (homogeneous_linearPullback L hom)
    · intro x
      have hit : D (J (L x))=D x := (pairs _).trans (e.apply_symm_apply _)
      rw [eval_linearPullback,show eval (L x) G=eval (J (L x)) F from eval_linearPullback ..,
        value,value (J (L x)),hit]
    · rw [Cardinal.mk_fintype]
      exact_mod_cast size
  refine ⟨G,L,J,M,B,C,split,poly,splitQuotient_geoForm L J split geo hom poly,?_,sym,det,bh,ch,?_,only,?_⟩
  · exact (effective_le_variables G).antisymm (rank.symm.le.trans
      ((congrArg effective poly).le.trans (effective_pullback_le_effective L G)))
  · rwa [←tailRestriction_eq B]
  intro x t
  have point : D (J (Fin.append x t))=(x,t) := (pairs _).trans (e.apply_symm_apply (x,t))
  rw [show eval (Fin.append x t) G=eval (J (Fin.append x t)) F from eval_linearPullback ..,value,point]
  rfl

/-- The residue frame for the general ternary-output model of the count for a large ternary
quadratic block. -/
theorem largeTernary_residueFrame {k : Type} [Field k] [Fintype k] {n m : ℕ} {F : Poly k n}
    (size : 3≤Fintype.card k) (geo : geoForm 3 F) (rank : effective F=m+3) (shape : ternaryBlock F m false) :
    ∃ (G : Poly k (m+3)) (L : Vec k n →ₗ[k] Vec k (m+3)) (J : Vec k (m+3) →ₗ[k] Vec k n)
      (M : Mat k m) (B : Fin m → Poly k 3) (C : Poly k 3),
      (∀ x,L (J x)=x) ∧ F=linearPullback L G ∧ geoForm 3 G ∧ effective G=m+3 ∧
      M.IsSymm ∧ M.det≠0 ∧ (∀ i,(B i).IsHomogeneous 2) ∧ C.IsHomogeneous 3 ∧
      2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) ∧
      ∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B (fun z ↦ eval z C) x t := by
  obtain ⟨G,L,J,M,B,C,right,poly,g,eff,sym,det,bh,ch,rank,_,form⟩ :=
    largeTernary_residueFrameWithBinary size geo rank shape
  exact ⟨G,L,J,M,B,C,right,poly,g,eff,sym,det,bh,ch,rank,form⟩

/-- All original frequencies are retained. The transform vanishes
away from the annihilator of the original vertex directions and gains
exactly their cardinality in the upper bound. -/
theorem largeTernary_singleTransform_pullback {k : Type} [Field k] [Fintype k] {m n : ℕ}
    (F : Poly k n) (G : Poly k (m+3)) (L : Vec k n →ₗ[k] Vec k (m+3)) (J : Vec k (m+3) →ₗ[k] Vec k n)
    (split : ∀ y,L (J y)=y) (poly : F=linearPullback L G)
    (M : Mat k m) (symm : M.IsSymm) (nonsing : M.det≠0) (B : Fin m → Poly k 3) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) G=quadricZeroCentreModel M B C x t)
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (l : Vec k n) :
    let S := {z : Vec k (m+3) | (back (m:=m) (n:=3) z) 0≠0}
    let T := singleFT ψ (centered F (L ⁻¹' S)) l
    (¬(∀ v∈L.ker,dot l v=0) → T=0) ∧ ‖T‖≤residueSize k^((finrank k L.ker:ℝ)+m/2+3) := by
  intro S T
  have mask : centered F (L ⁻¹' S)=centered G S ∘ L := by
    funext x
    have mem : x∈L ⁻¹' S ↔ L x∈S := Iff.rfl
    by_cases on : L x∈S <;> by_cases zero : eval (L x) G=0 <;>
      simp [poly,Function.comp_apply,centered,mem,eval_linearPullback L x G,on,zero]
  have lift := singleFT_surjectivePullback ψ nt L J split (centered G S) l
  have annihilator := quotientFourierFrequency_iff L J split l
  have zero (out : ¬(∀ v∈L.ker,dot l v=0)) : T=0 := by
    dsimp only [T]
    rw [mask]
    exact lift.2 (fun h ↦ out (annihilator.mp h))
  refine ⟨zero,?_⟩
  have qp : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hit : ∀ v∈L.ker,dot l v=0
  · have bound := largeTernary_singleTransform G M symm nonsing B C model ψ nt odd (quotientFourierFrequency J l)
    change ‖singleFT ψ (centered F (L ⁻¹' S)) l‖≤_
    rw [mask,lift.1 (annihilator.mpr hit),norm_mul,norm_pow,Complex.norm_natCast,
      add_assoc,Real.rpow_add qp,Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left bound (pow_nonneg qp.le _)
  · rw [zero hit,norm_zero]
    exact Real.rpow_nonneg qp.le _

end DimensionGrowth
