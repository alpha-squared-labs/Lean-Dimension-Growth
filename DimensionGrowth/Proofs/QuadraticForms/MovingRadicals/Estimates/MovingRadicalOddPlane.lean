/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOddDirections
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayScalarTransform
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularRays
import all DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalActualCentres
import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPlaneDeletion
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! Punctured odd-rank ray estimates retain both endpoint tests. An original
scalar pair sums over at most q+1 rays, and off the common frequency space
only the bounded direction divisor can contribute. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay MovingEightPair
variable {k : Type} [Field k] [Fintype k] {N r d : ℕ}

private theorem maskedScale {E : Poly k 2} (form : E.IsHomogeneous d) (q u v : Vec k 2)
    (f : k → ℂ) (B A : ℝ) (nn : 0≤A) (amp : ∀ c,‖f c‖≤A) (full : ‖∑ c,f c‖≤B) (pos : 0≤B) :
    ‖∑ c : k,if eval (c • q+u) E≠0 ∧ eval (c • q+v) E≠0 then f c else 0‖≤B+2*d*A := by
  let keep (c : k) := eval (c • q+u) E≠0 ∧ eval (c • q+v) E≠0
  by_cases meeting : ∃ c,keep c
  swap
  · push Not at meeting
    simp only [show ∀ c,¬(eval (c • q+u) E≠0 ∧ eval (c • q+v) E≠0) from meeting,ite_false,sum_const_zero,norm_zero]
    positivity
  let Bad := univ.filter (fun c ↦ ¬keep c)
  have cnt := scaleEndpoints_card E form q u v meeting
  let summ := ∑ c,if keep c then f c else 0
  apply (norm_le_norm_sub_add summ (∑ c,f c)).trans
  have diff : ‖summ-∑ c,f c‖≤(Bad.card:ℝ)*A := by
    dsimp only [summ];rw [←sum_sub_distrib]
    calc
      _ ≤ ∑ c : k,if ¬keep c then A else 0 := by
        apply (norm_sum_le ..).trans (sum_le_sum _)
        intro c _;by_cases yes : keep c <;> simp [yes,amp]
      _ = _ := by rw [←sum_filter,sum_const,nsmul_eq_mul]
  have cost : (Bad.card:ℝ)≤2*d := by exact_mod_cast cnt
  linarith only [add_le_add (diff.trans (mul_le_mul_of_nonneg_right cost nn)) full]

private theorem projectiveRayBound (g : Vec k 2 → ℂ) (G : Finset (Point k 2))
    (zero : g 0=0) (live : ∀ t (nt : t≠0),g t≠0 → Projectivization.mk k t nt∈G)
    (A : ℝ) (ray : ∀ γ∈G,‖∑ c : k,if c=0 then 0 else g (c • γ.rep)‖≤A) :
    ‖∑ t,g t‖≤G.card*A := by
  have loc (t : Vec k 2) : g t=∑ γ∈G,if onRay γ t then g t else 0 := by
    by_cases nt : t=0
    · simp [nt,zero]
    simp only [onRay_iff nt,sum_ite_eq']
    by_cases yes : Projectivization.mk k t nt∈G
    · simp [yes]
    · simp [yes,not_ne_iff.mp (mt (live t nt) yes)]
  have eq (γ : Point k 2) : (∑ t : Vec k 2,if onRay γ t then g t else 0)=∑ c : k,if c=0 then 0 else g (c • γ.rep) := by
    have iff (t) : onRay γ t ↔ ∃ c : k,c≠0 ∧ c • γ.rep=t := by
      rw [onRay,γ.submodule_eq,Submodule.mem_span_singleton]
      constructor
      · rintro ⟨nt,c,eq⟩;exact ⟨c,fun z ↦ nt (eq ▸ (by rw [z,zero_smul])),eq⟩
      · rintro ⟨c,nz,eq⟩;exact ⟨eq ▸ smul_ne_zero nz γ.rep_ne_zero,c,eq⟩
    simp_rw [iff]
    rw [Pencil.raySum _ γ.rep_ne_zero g]
    simp only [ite_not]
  calc
    _ = ‖∑ γ∈G,∑ t : Vec k 2,if onRay γ t then g t else 0‖ := congrArg norm
      ((sum_congr rfl (fun t _ ↦ loc t)).trans (sum_comm ..))
    _ ≤ ∑ _γ∈G,A := (norm_sum_le ..).trans (sum_le_sum fun γ h ↦ (eq γ ▸ ray γ h))
    _ = _ := by simp

theorem oddMaskedPairBounds (N E : ℕ) : ∃ (A : ℝ) (p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k → ∀ (r : ℕ),Odd r →
    ∀ (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)),F.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (d : ℕ) (D : Poly k 2) (pos : 0<d),d≤E → ∀ (form : D.IsHomogeneous d),
    let M := EndpointOpen.ofForm D form pos
    (∀ t,M.test t → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
    (∀ t,M.test t → eta P t=0) → ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (z : Vec k ((N+2)+(N+2))) (a : Vec k 2),
    let T := genericPairTerm ψ F M.test M.test (front z) (back z) a
    let B := A*residueSize k^((N:ℝ)-r/2+1/2)
    ‖T‖≤(residueSize k+1)*B ∧ (pairFrequency F (front z) (back z) a∉curveFrequencySpace P M.test → ‖T‖≤(r+3)*B) := by
  obtain ⟨C,pC,pc,scale⟩ := oddDirectionWeil N
  let A := C+2*E
  have na : 0≤A := by dsimp [A];positivity
  refine ⟨A,max pC 2,na,?_⟩
  intro k _ _ _ _ char r odd P I F hom model d D pos cap form M chart van ψ nt z a T B
  have char' : ringChar k≠2 := by omega
  let σ := a 0+a 1
  let ρ := a 1/σ
  let h := front (n:=N+2) z
  let w := back (m:=N+2) z
  let p := back (m:=N) (n:=2) h
  let v := pairFrequency F h w a
  let l := back (m:=N) (n:=2) (w+pairScale a • gradientAt F h)
  let β := (N:ℝ)-r/2
  let Q := residueSize k
  have qo : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have qp := zero_le_one.trans qo
  have nb : 0≤B := mul_nonneg na (Real.rpow_nonneg qp _)
  by_cases yes : a 0*a 1*σ≠0
  swap
  · rw [show T=0 from ite_eq_right yes,norm_zero];exact ⟨mul_nonneg (by positivity) nb,fun _ ↦ mul_nonneg (by positivity) nb⟩
  let keep (t : Vec k 2) := M.test t ∧ M.test (t-ρ • p) ∧ M.test (t+(1-ρ) • p)
  let g (t : Vec k 2) := if keep t then rayTangentSum ψ F t σ 1 v l else 0
  have den := (mul_ne_zero_iff.mp yes).2
  have value : ‖T‖=‖∑ t,g t‖ := by
    dsimp only [T];rw [genericPairTerm,ite_eq_left yes,normalCentre_fixedPair ψ hom M.test M.test h w _ _ den,norm_mul,AddChar.norm_apply,one_mul];rfl
  have zero : g 0=0 := ite_eq_right (fun ok ↦ M.zero ok.1)
  have ray (q : Vec k 2) : ‖∑ c : k,if c=0 then 0 else g (c • q)‖≤B := by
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
      simpa only [f,ite_eq_right nc,(chart q on).1] using rayTangent_norm_le ψ nt char' P model q (mul_ne_zero den nc) v l
    have full : ‖∑ c,f c‖≤C*Q^(β+1/2) := by
      simpa only [(chart q on).1] using scale k (by omega) P F model q ((chart q on).1.symm ▸ odd) (van q on) σ den v l ψ nt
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
  rw [value]
  refine ⟨originalPlaneRay_bound g zero B ray,?_⟩
  intro miss
  obtain ⟨e,H,dH,hH,nH,cut⟩ := frequencyDirectionDivisor P I M.test chart (Or.inl van) v miss
  let J := H*X 0
  let G := (hypersurface J).toFinite.toFinset
  obtain ⟨_,bound⟩ := zeroDimensional_pointCount _ (hypersurface_dimDegree (d:=0)
    (hH.mul (isHomogeneous_X k (0:Fin 2))) (mul_ne_zero nH (X_ne_zero _)) (by omega))
  rw [idealPoints_span_form] at bound
  have size : G.card≤r+3 := (by simpa only [G,J,←Set.ncard_eq_toFinset_card] using bound : G.card≤e+1).trans (by omega)
  apply (projectiveRayBound g G zero ?_ B (fun γ _ ↦ ray γ.rep)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast size) nb)
  intro t nonzero live
  have on : keep t := by by_contra no;exact live (ite_eq_right no)
  have actual : rayTangentSum ψ F t σ 1 v l≠0 := by
    simpa only [g,ite_eq_left on] using live
  have h := rayTangent_compatible ψ nt char' P model t σ 1 v l actual
  rw [one_pow,mul_one,←map_smul,←map_add] at h
  have mem := (radicalRestriction_zero_iff _ ((P.sym₀.smul _).add (P.sym₁.smul _)) _).mp h
  let γ := Projectivization.mk k t nonzero
  obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k t nonzero
  change (a:k) • t=γ.rep at rep
  have nz : (a:k)⁻¹≠0 := inv_ne_zero a.ne_zero
  have eq : (a:k)⁻¹ • γ.rep=t := by rw [←rep,smul_smul,inv_mul_cancel₀ a.ne_zero,one_smul]
  have pt : t∈actualCentres P M σ v := mem_filter.mpr ⟨mem_univ _,on.1,mem⟩
  have ok := compatibleScale P M σ v γ.rep nz (eq ▸ pt)
  apply (hypersurface J).toFinite.mem_toFinset.mpr
  change eval γ.rep (H*X 0)=0
  rw [map_mul,cut _ ok.1 ok.2.1,zero_mul]

end DimensionGrowth.MovingRadical
