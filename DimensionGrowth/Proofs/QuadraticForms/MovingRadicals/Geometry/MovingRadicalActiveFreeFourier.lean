/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalNormalBase
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalNormalLayers
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalActiveNormalTrace
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalCurveFourierSupport
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalScalarProjection
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalFreeCurveRows
import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilFrequencySupports
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilNormalPolynomials
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! The degree-two support for a normal compatibility curve adds one
to the codimension of the free-scalar base before the scalar average. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil MaskedRay

theorem activeFreeFourierRows (N r E j₀ : ℕ) (wide : 7≤N) (cap₀ : j₀≤(N+2)+N)
    (β K : ℝ) (nn : 0≤K) :
    let α := (N:ℝ)-r/2+(1/2:ℝ)
    β≤α+1 → 6*α-j₀≤5*(N:ℝ)-6 → 6*β-(j₀+1:ℕ)≤5*(N:ℝ)-6 →
    ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p<ringChar k → 3≤Fintype.card k →
    ∀ (P : Pencil k N) (I : Fin r ↪ Fin N) (F : Poly k (N+2)),F.IsHomogeneous 3 → effective F=N+2 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (d : ℕ) (D : Poly k 2) (pos : 0<d),d≤E → ∀ (form : D.IsHomogeneous d),
    let M := EndpointOpen.ofForm D form pos
    (∀ t,M.test t → (P.matrix t).rank=r ∧ ((P.matrix t).submatrix I I).det≠0) →
    (∀ t,M.test t → eta P t≠0) → ∀ (p q : Vec k 2),M.test p → M.test q → p 0*q 1-p 1*q 0≠0 →
    j₀≤N-finrank k (curveFrequencySpace P M.test)+min (N-(r+1)) 2 →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    (∀ z a,‖freeCurveTerm P F ψ M.test M z a‖≤K*residueSize k^β) →
    fitsFifth (fun z ↦ if front (n:=N+2) z=0 then 0 else scalarPlaneAverage (freeCurveTerm P F ψ M.test M z)) C b := by
  intro α jump low high
  obtain ⟨b₀,grid⟩ := curveFreeGrid N
  obtain ⟨d₀,p₀,envelope⟩ := normalBaseEnvelope N b₀ j₀ cap₀
  obtain ⟨s,sized⟩ := activeNormalTwists_size N r E
  obtain ⟨e,p₁,A,nA,fourier⟩ := curveFourierSupport s
  obtain ⟨B₁,B₀,layers⟩ := normalLayer_support N e d₀
  let C := max K A
  have nC : 0≤C := nn.trans (le_max_left ..)
  obtain ⟨R,b,nonneg,rows⟩ := supportedScalarProjection N B₁ B₀ (j₀+1) j₀ wide (by omega) (by omega) α β C nC low high
  refine ⟨b,⌈R⌉₊,max 2 (max p₀ p₁),?_⟩
  intro k _ _ _ _ char card P I F hom full model d D pos cap form M chart active p q hp hq apart dim ψ nt fixed
  let n := N+2
  let V := curveFrequencySpace P M.test
  let T := freeCurveTerm P F ψ M.test M
  let Q := residueSize k
  have qp : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have qo : 1≤Q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  have rk : r≤N := by simpa using Fintype.card_le_of_embedding I
  have caps (t) (on : M.test t) : (N-(r+1))+finrank k (rayFrequencySpace P t)≤N := by
    have lim : finrank k (rayFrequencySpace P t)≤N := (rayFrequencySpace P t).finrank_le.trans (by simp [Vec])
    rw [rayFrequencySpace_finrank,ite_eq_right (show radicalRestriction (P.matrix t) (fun i ↦ eval t (P.b i))≠0 from active t on),(chart t on).1] at lim ⊢;omega
  obtain ⟨S,cS,cod,land⟩ := grid k card P F hom full model M.test p q hp hq apart (N-(r+1)) caps
  obtain ⟨Y,cY,CY,lift⟩ := envelope k (by omega) S cS (codim_subset Set.Subset.rfl cod dim)
  let X := activeNormalTwists P I F D
  obtain ⟨W,cW,fibres,off⟩ := fourier k (by omega) (normalBaseArity N) 4 X ψ nt
    (sized k P I F D hom (form.totalDegree_le.trans cap)) (activeNormalTwists_finite P I F D) (activeNormalTwists_curve P I F D p (chart p hp).1 (chart p hp).2 (active p hp))
  obtain ⟨cB,dB,cH,dH⟩ := layers _ Y W cY cW j₀ 1 cap₀ (by decide) CY fibres
  have insert (z : Vec k (n+n)) (g : front (n:=2) (gradientAt F (front (n:=n) z))∈V)
      (v : front (m:=N) (n:=2) (back (m:=n) z)∈V) : geomGrid (normalLayerBase Y) z := by
    apply (normalLayerBase_grid Y z).mpr
    apply lift
    intro l
    let h := front (n:=n) z
    let w := front (n:=2) (back (m:=n) z)
    have left : front (n:=n) (Fin.append h (Fin.append w l))=h := funext (Fin.append_left h (Fin.append w l))
    have right := funext (Fin.append_right h (Fin.append w l))
    apply land (Fin.append h (Fin.append w l))
    · rw [left];exact g
    ·
      change front (n:=2) (back (m:=n) (Fin.append h (Fin.append w l)))∈V
      rw [show back (m:=n) (Fin.append h (Fin.append w l))=Fin.append w l from right,
        show front (n:=2) (Fin.append w l)=w from funext (Fin.append_left w l)]
      exact v
  have each (z a) : ‖T z a‖≤C*Q^β := (fixed z a).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg qp.le _))
  have result := rows k (normalLayerBase Y) (normalLayer Y W) T cB dB cH dH
    (fun z nz ↦ (freeCurve_live P F ψ M.test M z nz).elim (insert z))
    (fun z ↦ average_norm_le _ _ ((sum_le_sum (fun a _ ↦ each z a)).trans_eq (by simp [Vec,Q,residueSize])))
    (fun z a ↦ (each z a).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le qo jump) nC))
    (fun z a absent ↦ by
      by_cases dead : T z a=0
      · rw [dead,norm_zero];exact mul_nonneg nC (Real.rpow_nonneg qp.le _)
      let h := front (n:=n) z
      let w := back (m:=n) z
      have keep : front (n:=2) (gradientAt F h)∈V ∧ pairFrequency F h w a∈V := by
        by_contra no;exact dead (ite_eq_right no)
      have value : T z a=genericPairTerm ψ F M.test M.test h w a := ite_eq_left keep
      have live : a 0*a 1*(a 0+a 1)≠0 := by intro zero;exact dead (value.trans (ite_eq_right (not_not.mpr zero)))
      have v : front (n:=2) w∈V := by
        have sub := V.sub_mem keep.2 (V.smul_mem (pairScale a) keep.1)
        change front (n:=2) w+pairScale a • front (n:=2) (gradientAt F h)-pairScale a • front (n:=2) (gradientAt F h)∈V at sub
        simpa only [add_sub_cancel_right] using sub
      have outside : ¬geomGrid W (Fin.append (normalParameter a h (front (n:=2) w)) (back (m:=N) w)) :=
        fun hit ↦ absent ⟨insert z keep.1 v,(normalScalarFibre_grid W z a).mpr (by simpa only [normalParameter] using hit)⟩
      rw [value,activeNormalTrace ψ nt (by omega) hom P I model D form pos h w a live chart]
      have est := mul_le_mul_of_nonneg_left (off _ outside) (Real.rpow_nonneg qp.le ((N:ℝ)-r/2))
      apply est.trans
      change Q^((N:ℝ)-r/2)*(A*Q^((1/2:ℝ)))≤C*Q^α
      rw [show α=(N:ℝ)-r/2+(1/2:ℝ) from rfl,Real.rpow_add qp]
      calc
        _ = A*(Q^((N:ℝ)-r/2)*Q^((1/2:ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg (Real.rpow_nonneg qp.le _) (Real.rpow_nonneg qp.le _)))
  exact result.monoConstant (Nat.le_ceil _)

end DimensionGrowth.MovingRadical
