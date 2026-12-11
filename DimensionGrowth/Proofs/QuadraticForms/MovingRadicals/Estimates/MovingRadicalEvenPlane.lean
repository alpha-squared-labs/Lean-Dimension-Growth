/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalEvenDirection
import all DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOddPlane
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarTransform
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularRays
import all DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalActualCentres
import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPlaneDeletion
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! A nonzero Laurent coefficient in the direction variable gives
square-root scale cancellation outside its bounded-degree zero locus.
The discarded plane points are counted in the original finite field. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay MovingEightPair
variable {k : Type} [Field k] [Fintype k] {N r d : ℕ}

theorem varyingPlane_fixedPair (N E : ℕ) : ∃ (A : ℝ) (p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
    ∀ (P : Pencil k N) (I : Fin 6 ↪ Fin N) (F : Poly k (N+2)),F.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (d : ℕ) (D : Poly k 2) (pos : 0<d),d≤E → ∀ (form : D.IsHomogeneous d),
    let M := EndpointOpen.ofForm D form pos
    (∀ t,M.test t → (P.matrix t).rank=6 ∧ ((P.matrix t).submatrix I I).det≠0) →
    (∀ t,M.test t → eta P t=0) → ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (z : Vec k ((N+2)+(N+2))) (a : Vec k 2),
    let T := genericPairTerm ψ F M.test M.test (front z) (back z) a
    let v := pairFrequency F (front z) (back z) a
    let l := back (m:=N) (n:=2) (back (m:=N+2) z+pairScale a • gradientAt F (front z))
    let Q := principalPencil P I
    (rayLinearForm Q (v ∘ I) l≠0 ∨ rayInverseForm Q (v ∘ I)≠0) →
    ‖T‖≤A*residueSize k^((N:ℝ)-6/2+3/2) := by
  obtain ⟨C,pC,pc,scale⟩ := evenDirectionWeil N
  let A := C+2*E
  have na : 0≤A := by dsimp [A];positivity
  refine ⟨2*A+7,max pC 2,by positivity,?_⟩
  intro k _ _ _ _ char P I F hom model d D pos cap form M chart van ψ nt z a T ν ell Q' varies
  obtain ⟨H,m,hH,nonzero,degree,detect⟩ : ∃ (H : Poly k 2) (m : ℕ),H.IsHomogeneous m ∧ H≠0 ∧ m≤7 ∧
      ∀ q,eval q H≠0 → (eval q (rayLinearForm Q' (ν ∘ I) ell)≠0 ∨ eval q (rayInverseForm Q' (ν ∘ I))≠0) := by
    obtain ⟨lin,inv⟩ := rayCoefficient_degrees Q' (ν ∘ I) ell
    rcases varies with L|R
    · exact ⟨_,7,lin,L,by decide,fun _ nz ↦ Or.inl nz⟩
    · exact ⟨_,5,inv,R,by decide,fun _ nz ↦ Or.inr nz⟩
  have char' : ringChar k≠2 := by omega
  let σ := a 0+a 1
  let ρ := a 1/σ
  let h := front (n:=N+2) z
  let w := back (m:=N+2) z
  let p := back (m:=N) (n:=2) h
  let v := pairFrequency F h w a
  let l := back (m:=N) (n:=2) (w+pairScale a • gradientAt F h)
  let β := (N:ℝ)-6/2
  let Q := residueSize k
  have qo : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have qp := zero_le_one.trans qo
  let B := A*Q^(β+1/2)
  have nb : 0≤B := mul_nonneg na (Real.rpow_nonneg qp _)
  by_cases yes : a 0*a 1*σ≠0
  swap
  · rw [show T=0 from ite_eq_right yes,norm_zero];exact mul_nonneg (by positivity) (Real.rpow_nonneg qp _)
  let keep (t : Vec k 2) := M.test t ∧ M.test (t-ρ • p) ∧ M.test (t+(1-ρ) • p)
  let g (t : Vec k 2) := if keep t then rayTangentSum ψ F t σ 1 v l else 0
  have den := (mul_ne_zero_iff.mp yes).2
  have value : ‖T‖=‖∑ t,g t‖ := by
    dsimp only [T];rw [genericPairTerm,ite_eq_left yes,normalCentre_fixedPair ψ hom M.test M.test h w _ _ den,norm_mul,AddChar.norm_apply,one_mul];rfl
  have zero : g 0=0 := ite_eq_right (fun ok ↦ M.zero ok.1)
  let g' (t : Vec k 2) := if eval t H≠0 then g t else 0
  have ray (q : Vec k 2) (varies : eval q H≠0) : ‖∑ c : k,if c=0 then 0 else g (c • q)‖≤B := by
    by_cases on : M.test q
    swap
    · have dead (c : k) : (if c=0 then 0 else g (c • q))=0 := by
        by_cases nc : c=0
        · simp [nc]
        rw [ite_eq_right nc];exact ite_eq_right (fun hit ↦ on ((M.smul q nc).mp hit.1))
      simp_rw [dead];simpa only [sum_const_zero,norm_zero] using nb
    let f (c : k) := if c=0 then 0 else rayTangentSum ψ F q σ c v l
    have amp (c : k) : ‖f c‖≤Q^β := by
      by_cases nc : c=0
      · simpa [f,nc] using Real.rpow_nonneg qp β
      simpa only [f,β,Q,Nat.cast_ofNat,ite_eq_right nc,(chart q on).1] using rayTangent_norm_le ψ nt char' P model q (mul_ne_zero den nc) v l
    have full : ‖∑ c,f c‖≤C*Q^(β+1/2) := by
      simpa only [(chart q on).1] using scale k (by omega) P I F model q (chart q on).1 (chart q on).2 (van q on) σ den v l (detect q varies) ψ nt
    have cmp : Q^β≤Q^(β+1/2) := Real.rpow_le_rpow_of_exponent_le qo (by linarith)
    have est := maskedScale form q (-(ρ • p)) ((1-ρ) • p) f _ _ (Real.rpow_nonneg qp _) amp full (mul_nonneg pc.le (Real.rpow_nonneg qp _))
    have term (c : k) : (if c=0 then 0 else g (c • q))=
        (if eval (c • q+ -(ρ • p)) D≠0 ∧ eval (c • q+(1-ρ) • p) D≠0 then f c else 0) := by
      by_cases nc : c=0
      · simp [nc,f]
      simp only [ite_eq_right nc,g,keep,(M.smul q nc).mpr on,true_and,f,rayTangentSum,one_smul,sub_eq_add_neg]
      congr 1
    simp_rw [term]
    apply est.trans
    change C*Q^(β+1/2)+2*d*Q^β≤(C+2*E)*Q^(β+1/2)
    rw [add_mul];apply add_le_add_right
    exact mul_le_mul (by exact_mod_cast (Nat.mul_le_mul_left 2 cap)) cmp (Real.rpow_nonneg qp _) (by positivity)
  have most : ‖∑ t,g' t‖≤(Q+1)*B := by
    apply originalPlaneRay_bound _ (by simp [g',zero]) B
    intro q
    by_cases awake : eval q H≠0
    · have eq (c : k) : (if c=0 then 0 else g' (c • q))=(if c=0 then 0 else g (c • q)) := by
        by_cases off : c=0
        · simp [off]
        simp only [g',hH.eval_smul,ite_eq_left (mul_ne_zero (pow_ne_zero _ off) awake)]
      simpa only [eq] using ray q awake
    have eq (c : k) : (if c=0 then 0 else g' (c • q))=0 := by simp [g',hH.eval_smul,not_ne_iff.mp awake]
    simp only [eq,sum_const_zero,norm_zero];exact nb
  have amp (t : Vec k 2) : ‖g t‖≤Q^β := by
    by_cases ok : keep t
    · simpa only [g,β,Q,Nat.cast_ofNat,ite_eq_left ok,(chart t ok.1).1] using rayTangent_norm_le ψ nt char' P model t (by simpa using den : σ*1≠0) v l
    simp only [g,ite_eq_right ok,norm_zero];exact Real.rpow_nonneg qp _
  let Bad := univ.filter fun t : Vec k 2 ↦ eval t H=0
  have count : (Bad.card:ℝ)≤7*Q := by
    have bd := finiteFieldPolynomial_zeroCard (n:=1) H nonzero
    have eq : {t | eval t H=0}=(Bad : Set (Vec k 2)) := by ext t;simp [Bad]
    rw [eq,Set.ncard_coe_finset,pow_one] at bd
    change (Bad.card:ℝ)≤7*(Fintype.card k:ℝ)
    exact_mod_cast bd.trans (Nat.mul_le_mul_right _ (hH.totalDegree_le.trans degree))
  have diff : ‖∑ t,g t-∑ t,g' t‖≤(7*Q)*Q^β := by
    rw [←sum_sub_distrib]
    calc
      _ ≤ ∑ t : Vec k 2,if eval t H=0 then Q^β else 0 := (norm_sum_le ..).trans (sum_le_sum (fun t _ ↦ by
        by_cases h : eval t H=0 <;> simp [h,g',amp]))
      _ = (Bad.card:ℝ)*Q^β := by rw [←sum_filter,sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right count (Real.rpow_nonneg qp _)
  rw [value]
  apply (norm_le_norm_sub_add _ (∑ t,g' t)).trans ((add_le_add diff most).trans ?_)
  have same : Q*Q^(β+1/2)=Q^((N:ℝ)-6/2+3/2) := by
    rw [show (N:ℝ)-6/2+3/2=1+(β+1/2) from by dsimp [β];ring,Real.rpow_add (zero_lt_one.trans_le qo) 1 (β+1/2),Real.rpow_one]
  have half : Q^β≤Q^(β+1/2) := Real.rpow_le_rpow_of_exponent_le qo (by linarith)
  calc
    _ ≤ (7*Q)*Q^(β+1/2)+(2*Q)*B := add_le_add (mul_le_mul_of_nonneg_left half (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith) nb)
    _ = (2*A+7)*(Q*Q^(β+1/2)) := by dsimp [B];ring
    _ = _ := by rw [same]

end DimensionGrowth.MovingRadical
