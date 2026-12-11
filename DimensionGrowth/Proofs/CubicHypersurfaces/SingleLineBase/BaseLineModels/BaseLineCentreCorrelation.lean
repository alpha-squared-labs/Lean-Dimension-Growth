/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineCentreTrace
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry
import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! Orthogonality on the six original coefficient variables for the
extra-point displacement in `Claim.descendedSingularPlane`. Both masks are tested before summation
and both scalar sums retain their normalization. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]

/-- The nonopposite two-scalar term cut out by an extra-point displacement
and a centre on the base plane. The grid includes both endpoint masks. -/
def baseLineCentreCorrelation (ψ : AddChar k ℂ) (F : Poly k 10)
    (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (A : Vec k 7 →ₗ[k] Vec k 6) (h l : Vec k 10) : ℂ :=
  scalarPiece ψ F Set.univ (fun h x b r ↦
    let p := (e h).2
    (p 0≠0 ∨ p 1≠0) ∧ A (baseLineQuadraticValue p)=0 ∧ ((e x).2,b,r)∈baseLineCentreGrid A p) h l

private theorem baseLineCentreGrid_balance (A : Vec k 7 →ₗ[k] Vec k 6) (p : Vec k 4)
    (base : A (baseLineQuadraticValue p)=0) (x : Vec k 4) (b r : k)
    (mem : (x,b,r)∈baseLineCentreGrid A p) :
    b • A (baseLineQuadraticValue x)+r • A (baseLineQuadraticValue (x+p))=0 := by
  obtain ⟨reg,t₀,t₁,_,_⟩ := (Finset.mem_filter.mp mem).2
  let ρ := r/(b+r)
  let T := x+ρ • p
  let z : Vec k 2 := ![T 2,T 3]
  have plane : baseLineCoordinates k z=T := by
    funext i;fin_cases i
    · exact t₀.symm
    · exact t₁.symm
    · rfl
    · rfl
  have eq : baseLineCoordinates k z-ρ • p=x := by rw [plane,show T=x+ρ • p from rfl,add_sub_cancel_right]
  have bal := (baseLine_originalEndpointPhase A (0 : Poly k 4) p base 0 0 b r reg z).2.2.2.2.1
  change b • A (baseLineQuadraticValue (baseLineCoordinates k z-ρ • p))+
    r • A (baseLineQuadraticValue (baseLineCoordinates k z-ρ • p+p))=0 at bal
  rwa [eq] at bal

/-- At the original displacement and frequency the coefficient sum forces
its six dual coordinates to vanish. Its exact multiplier q^4 includes both
factors q⁻¹ from the two scalar sums. -/
theorem baseLineCentreCorrelation_eq (ψ : AddChar k ℂ) (nt : ψ≠1) (F : Poly k 10)
    (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (A : Vec k 7 →ₗ[k] Vec k 6) (G : Poly k 4)
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (A (baseLineQuadraticValue x))+eval x G)
    (h l : Vec k 10) :
    let p := (e h).2
    let v := normalCovector e l
    baseLineCentreCorrelation ψ F e A h l =
      if (p 0≠0 ∨ p 1≠0) ∧ A (baseLineQuadraticValue p)=0 ∧ v=0 then
        (Fintype.card k:ℂ)^4 * baseLineCentreTrace ψ G A p (e h).1 (tangentCovector e l)
      else 0 := by
  classical
  intro p v
  let H x := A (baseLineQuadraticValue x)
  let c := (e h).1
  let w := tangentCovector e l
  let g (x : Vec k 4) (b r : k) := b*eval x G+r*(dot c (H (x+p))+eval (x+p) G)+dot w x
  by_cases good : (p 0≠0 ∨ p 1≠0) ∧ A (baseLineQuadraticValue p)=0
  swap
  · have bad := not_and_or.mp good
    rcases bad with inactive | nonbase
    · simp [baseLineCentreCorrelation,scalarPiece,phaseSum,p] at inactive ⊢
      simp_all
    · simp [baseLineCentreCorrelation,scalarPiece,phaseSum,p] at nonbase ⊢
      simp_all
  have swap (a : Vec k 6) (x : Vec k 4) : e.symm (a,x)+h=e.symm (a+c,x+p) := by
    apply e.injective
    rw [map_add,e.apply_symm_apply,e.apply_symm_apply]
    rfl
  have linear (a : Vec k 6) (x : Vec k 4) (b r : k) (mem : (x,b,r)∈baseLineCentreGrid A p) :
      b*eval (e.symm (a,x)) F+r*eval (e.symm (a,x)+h) F+dot l (e.symm (a,x))=dot v a+g x b r := by
    have bal := congrArg (fun u : Vec k 6 ↦ a ⬝ᵥ u) (baseLineCentreGrid_balance A p good.2 x b r mem)
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_zero] at bal
    rw [swap,form,form,endpoint_dualFrame]
    change b*(a ⬝ᵥ H x+eval x G)+r*((a+c) ⬝ᵥ H (x+p)+eval (x+p) G)+(dot v a+dot w x)=
      dot v a+(b*eval x G+r*(c ⬝ᵥ H (x+p)+eval (x+p) G)+dot w x)
    rw [add_dotProduct]
    change b*(a ⬝ᵥ H x)+r*(a ⬝ᵥ H (x+p))=0 at bal
    linear_combination bal
  let q : ℂ := Fintype.card k
  have nonzero : q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have slice (b r : k) :
      phaseSum ψ {y | appendMask Set.univ h y ∧
        ((e h).2 0≠0 ∨ (e h).2 1≠0) ∧ A (baseLineQuadraticValue (e h).2)=0 ∧
          ((e y).2,b,r)∈baseLineCentreGrid A p}
        (fun y ↦ b*eval y F+r*eval (y+h) F+dot l y) =
      (if v=0 then q^6 else 0) * ∑ x : Vec k 4, if (x,b,r)∈baseLineCentreGrid A p then ψ (g x b r) else 0 := by
    unfold phaseSum
    rw [←e.symm.toEquiv.sum_comp,Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Set.mem_ofPred_eq,appendMask,Set.mem_univ,true_and,LinearEquiv.coe_toEquiv,e.apply_symm_apply]
    change (∑ a : Vec k 6,if (p 0≠0 ∨ p 1≠0) ∧ A (baseLineQuadraticValue p)=0 ∧
      (x,b,r)∈baseLineCentreGrid A p then ψ (b*eval (e.symm (a,x)) F+r*eval (e.symm (a,x)+h) F+
        dot l (e.symm (a,x))) else 0)=_
    by_cases mem : (x,b,r)∈baseLineCentreGrid A p
    · simp only [good.1,good.2,mem,true_and,ite_true,linear _ x b r mem,AddChar.map_add_eq_mul]
      rw [←Finset.sum_mul,sum_char_dot ψ nt]
    · simp [mem]
  have trace : (∑ b : k, ∑ r : k, ∑ x : Vec k 4,
      if (x,b,r)∈baseLineCentreGrid A p then ψ (g x b r) else 0) =
      baseLineCentreTrace ψ G A p c w := by
    change _=∑ y ∈ baseLineCentreGrid A p,ψ (g y.1 y.2.1 y.2.2)
    rw [←Fintype.sum_ite_mem (baseLineCentreGrid A p) (fun y ↦ ψ (g y.1 y.2.1 y.2.2)),
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    calc
      _ = ∑ b : k, ∑ x : Vec k 4, ∑ r : k,
          if (x,b,r)∈baseLineCentreGrid A p then ψ (g x b r) else 0 :=
        Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have total : baseLineCentreCorrelation ψ F e A h l =
      q⁻¹^2*(∑ b : k, ∑ r : k, (if v=0 then q^6 else 0) * ∑ x : Vec k 4,
        if (x,b,r)∈baseLineCentreGrid A p then ψ (g x b r) else 0) := by
    unfold baseLineCentreCorrelation scalarPiece
    exact congrArg (q⁻¹^2*·) (Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ slice b r)
  rw [total]
  simp_rw [←Finset.mul_sum]
  rw [trace]
  by_cases van : v=0
  · simp only [good.1,good.2,van,true_and,ite_true]
    change q⁻¹^2*(q^6*_) = q^4*_
    field_simp
    rfl
  · simp [good,van]

/-- The zero, ordinary and full-amplitude alternatives for the actual
normalized term. The ordinary support has p on one ray and v zero,
and the full term lies on the additional five frequency tests. -/
theorem baseLineCentreCorrelation_rows (ψ : AddChar k ℂ) (nt : ψ≠1) (F : Poly k 10)
    (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (A : Vec k 7 →ₗ[k] Vec k 6) (one : finrank k A.ker=1)
    (G : Poly k 4) (hom : G.IsHomogeneous 3)
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (A (baseLineQuadraticValue x))+eval x G)
    (p₀ : Vec k 4) (off : p₀ 0≠0 ∨ p₀ 1≠0) (base : A (baseLineQuadraticValue p₀)=0)
    (s : Vec k (10+10)) :
    let h := front (n:=10) s
    let l := back (m:=10) s
    let q := residueSize k
    let V := baseLineCentreCorrelation ψ F e A h l
    V=0 ∨ ((e h).2∈k ∙ p₀ ∧ normalCovector e l=0 ∧ ‖V‖≤4*q^7) ∨
      (normalPair_twistFrame e s∈baseLineJointExceptional G A p₀ ∧ ‖V‖≤q^8) := by
  intro h l q V
  let p := (e h).2
  let v := normalCovector e l
  let c := (e h).1
  let w := tangentCovector e l
  have eq := baseLineCentreCorrelation_eq ψ nt F e A G form h l
  change V=(if (p 0≠0 ∨ p 1≠0) ∧ A (baseLineQuadraticValue p)=0 ∧ v=0 then _ else 0) at eq
  by_cases present : (p 0≠0 ∨ p 1≠0) ∧ A (baseLineQuadraticValue p)=0 ∧ v=0
  swap
  · exact Or.inl (eq.trans (ite_eq_right present))
  rw [ite_eq_left present] at eq
  have norm : ‖V‖=q^4*‖baseLineCentreTrace ψ G A p c w‖ := by
    rw [eq,norm_mul,norm_pow,Complex.norm_natCast]
    rfl
  obtain ⟨all,usual⟩ := baseLineCentreTrace_bounds A one G hom p present.1 present.2.1 c w ψ nt
  change ‖baseLineCentreTrace ψ G A p c w‖≤q^4 at all
  change _ → ‖baseLineCentreTrace ψ G A p c w‖≤4*q^3 at usual
  let joint := baseLineJointExceptional G A p₀
  have read := baseLineJointExceptional_iff A G p₀ one off base p v c w
  have original : normalPair_twistFrame e s=Fin.append (Fin.append p v) (Fin.append c w) :=
    normalPair_twistFrame_apply e s
  by_cases limit : normalPair_twistFrame e s∈joint
  · refine Or.inr (Or.inr ⟨limit,?_⟩)
    rw [norm]
    exact (mul_le_mul_of_nonneg_left all (by positivity : 0≤q^4)).trans_eq (by ring)
  have fail : ¬(baseLineEndpointPhase G p (A.comp (baseLineMixedMap p)) c=0 ∧ w 2=0 ∧ w 3=0 ∧ dot w p=0) := by
    intro four
    exact limit (original ▸ read.mpr ⟨present.1,present.2.1,present.2.2,four⟩)
  have ray := ((baseLineQuotient_zeroFibre A one p₀ off base p).mp present.2.1).resolve_left
    (fun t ↦ present.1.elim (· t.1) (· t.2))
  refine Or.inr (Or.inl ⟨ray,present.2.2,?_⟩)
  rw [norm]
  exact (mul_le_mul_of_nonneg_left (usual (by tauto)) (by positivity : 0≤q^4)).trans_eq (by ring)

end DimensionGrowth
