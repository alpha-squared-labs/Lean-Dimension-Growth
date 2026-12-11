/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitRulingSums
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitAxisChart
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingChart
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreRulingParameters
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreAxisParameters
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitAxisChart
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSingleIncidence

/-! The independent common-factor fibre of the split trilinear phase,
with both binary displacements nonzero. The rational chart is a
bijection on residue points including both endpoint exclusions. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem segreNormalExists (k : Type) [Field k] : ∃ M : NormalForms k 4 4, ∀ x,M.mapValue x=segreFourValues x := by
  have hom (i : Fin 4) : (segrePolynomial k i).IsHomogeneous 2 := by
    fin_cases i <;> exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
  have ind : LinearIndependent k (segrePolynomial k) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c rel i
    have atPoint (x : Vec k 4) : ∑ j,c j*segreFourValues x j=0 := by
      simpa only [smul_eq_C_mul,map_sum,map_mul,eval_C,segrePolynomial_eval,map_zero] using congrArg (eval x) rel
    fin_cases i <;> first
      | simpa [segreFourValues,Fin.sum_univ_four] using atPoint ![1,0,1,0]
      | simpa [segreFourValues,Fin.sum_univ_four] using atPoint ![1,0,0,1]
      | simpa [segreFourValues,Fin.sum_univ_four] using atPoint ![0,1,1,0]
      | simpa [segreFourValues,Fin.sum_univ_four] using atPoint ![0,1,0,1]
  exact ⟨⟨segrePolynomial k,hom,ind,0,isHomogeneous_zero _ _ _⟩,fun x ↦ funext (segrePolynomial_eval x)⟩

private def splitRulingData (s : Bool) (P Y V : Vec k 2) (l d t : k) : k × k × Vec k 4 :=
  (-(1+t)/(l*d),t/((l+1)*d),segreAxisBlocks s (l • P) (d • V+t • Y))

private def splitRulingEndpoint (s : Bool) (P Y V : Vec k 2) (w : k × k × Vec k 4) : Prop :=
  let p := segreAxisBlocks s P Y
  ((segreFourValues w.2.2≠0 ∧ segreFourValues (w.2.2+p)≠0) ∧ w.1*w.2.1*(w.1+w.2.1)≠0) ∧
    w.1 • segreFourValues w.2.2+w.2.1 • segreFourValues (w.2.2+p)= -segreRulingTensor s P V

private theorem rulingScalarSum (l d t : k) (nl : l≠0) (nd : d≠0) (nl1 : l+1≠0) :
    -(1+t)/(l*d)+t/((l+1)*d)= -(l+t+1)/(l*(l+1)*d) := by field_simp;ring

private theorem rulingData_valid (s : Bool) (P Y V : Vec k 2) (np : P≠0) (ind : segreRulingDet V Y≠0)
    (l d t : k) (h : segreSplitRulingOpen l d t) : splitRulingEndpoint s P Y V (splitRulingData s P Y V l d t) := by
  obtain ⟨⟨nd,nt,nt1⟩,nl,nl1,off⟩ := h
  have nt' : 1+t≠0 := by rwa [add_comm]
  have active (u : k) : d • V+u • Y≠0 := fun z ↦ nd (rulingBasis_zero V Y ind z).1
  have shift₁ : l • P+P=(l+1) • P := by rw [add_smul,one_smul]
  have shift₂ : d • V+t • Y+Y=d • V+(t+1) • Y := by rw [add_smul,one_smul,add_assoc]
  dsimp only [splitRulingEndpoint,splitRulingData];rw [rulingBlocks_add,shift₁,shift₂]
  refine ⟨⟨⟨fun z ↦ ((segreAxis_output_zero ..).mp z).elim (smul_ne_zero nl np) (active t),
    fun z ↦ ((segreAxis_output_zero ..).mp z).elim (smul_ne_zero nl1 np) (active (t+1))⟩,?_⟩,?_⟩
  · rw [rulingScalarSum l d t nl nd nl1]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (neg_ne_zero.mpr nt') (mul_ne_zero nl nd)) (div_ne_zero nt (mul_ne_zero nl1 nd)))
      (div_ne_zero (neg_ne_zero.mpr off) (mul_ne_zero (mul_ne_zero nl nl1) nd))
  · cases s <;> funext i <;> fin_cases i <;> simp [segreRulingTensor,segreAxisBlocks,segreFourValues] <;> field_simp <;> ring

private theorem rulingData_inj (s : Bool) (P Y V : Vec k 2) (np : P≠0) (ind : segreRulingDet V Y≠0)
    (l d t L D T : k) (eq : splitRulingData s P Y V l d t=splitRulingData s P Y V L D T) : l=L ∧ d=D ∧ t=T := by
  have sides := axis_blocks_injective s (show segreAxisBlocks s (l • P) (d • V+t • Y)=segreAxisBlocks s (L • P) (D • V+T • Y)
    from congrArg (fun v : k × k × Vec k 4 ↦ v.2.2) eq)
  have diff : (d-D) • V+(t-T) • Y=0 := by rw [sub_smul,sub_smul];abel_nf at sides ⊢;linear_combination sides.2
  have separate := rulingBasis_zero V Y ind diff
  exact ⟨smul_left_injective k np sides.1,sub_eq_zero.mp separate.1,sub_eq_zero.mp separate.2⟩

private theorem rulingData_surj (s : Bool) (P Y V : Vec k 2) (np : P≠0) (ind : segreRulingDet V Y≠0)
    (a r : k) (x : Vec k 4) (h : splitRulingEndpoint s P Y V (a,r,x)) :
    ∃ l d t : k,segreSplitRulingOpen l d t ∧ splitRulingData s P Y V l d t=(a,r,x) := by
  obtain ⟨M,tensor⟩ := segreNormalExists k
  let z := Fin.append x (![a,r] : Vec k 2)
  have head : front (n:=2) z=x := funext (Fin.append_left x _)
  have tail (i : Fin 2) : back (m:=4) z i= (![a,r]:Vec k 2) i := Fin.append_right x _ i
  have member : z∈twoEndpointFiber M (segreAxisBlocks s P Y) (segreRulingTensor s P V) := by
    dsimp only [twoEndpointFiber,Set.mem_ofPred_eq];rw [head,tail,tail,tensor,tensor]
    exact ⟨h.1.2,h.1.1.1,h.1.1.2,h.2⟩
  obtain ⟨l,d,t,nl,nl1,nd,eq⟩ := segreRuling_endpoint_parameters M tensor s P Y V np ind member
  have readd := congrArg (front (n:=2) (m:=4)) eq
  have left := congrArg (fun v : Vec k (4+2) ↦ back (m:=4) v 0) eq
  have right := congrArg (fun v : Vec k (4+2) ↦ back (m:=4) v 1) eq
  have read (i : Fin 2) : back (m:=4) (segreRulingParam s P Y V l d t) i=(![-(1+t)/(l*d),t/((l+1)*d)] : Vec k 2) i := Fin.append_right _ _ i
  have ae : a= -(1+t)/(l*d) := (tail 0).symm.trans (left.trans (read 0))
  have re : r=t/((l+1)*d) := (tail 1).symm.trans (right.trans (read 1))
  have xe : x=segreAxisBlocks s (l • P) (d • V+t • Y) := by
    simpa only [head,segreRulingParam,show ∀ (u : Vec k 4) (w : Vec k 2), front (n:=2) (Fin.append u w)=u from fun u w ↦ funext (Fin.append_left u w)] using readd
  have ab : a*r*(a+r)≠0 := h.1.2
  have nzA := left_ne_zero_of_mul (left_ne_zero_of_mul ab)
  have nzR := right_ne_zero_of_mul (left_ne_zero_of_mul ab)
  have nzS := right_ne_zero_of_mul ab
  have nt : t≠0 := fun zero ↦ nzR (by simp [re,zero])
  have nt1 : t+1≠0 := fun zero ↦ nzA (by rw [ae,add_comm 1 t,zero,neg_zero,zero_div])
  have off : l+t+1≠0 := fun zero ↦ nzS (by rw [ae,re,rulingScalarSum l d t nl nd nl1,zero,neg_zero,zero_div])
  exact ⟨l,d,t,⟨⟨nd,nt,nt1⟩,nl,nl1,off⟩,Prod.ext ae.symm (Prod.ext re.symm xe.symm)⟩

def segreRulingTwist (s : Bool) (P Y V : Vec k 2) (d w : Vec k 4) : Vec k 4 :=
  ![dot w (segreAxisBlocks s P 0),dot w (segreAxisBlocks s 0 V),
    dot d (segreRulingTensor s P V)+dot w (segreAxisBlocks s 0 Y),dot d (segreRulingTensor s P Y)]

private theorem rulingData_phase (s : Bool) (P Y V : Vec k 2) (d w : Vec k 4) (l z t : k) (lp : l+1≠0) (nz : z≠0) :
    let v := splitRulingData s P Y V l z t
    let c := segreRulingTwist s P Y V d w
    v.2.1*dot d (segreFourValues (v.2.2+segreAxisBlocks s P Y))+dot w v.2.2=
      l*c 0+segreSplitRulingPhase (c 1) (c 2) (c 3) z t := by
  let T := segreAxisBlocks s (l • P) (z • V+t • Y)
  let r := t/((l+1)*z)
  have head : r • segreFourValues (T+segreAxisBlocks s P Y)=t • segreRulingTensor s P V+
      (t*(t+1)/z) • segreRulingTensor s P Y := by
    cases s <;> funext i <;> fin_cases i <;> simp [T,r,segreRulingTensor,segreAxisBlocks,segreFourValues] <;> field_simp <;> ring
  have lin : T=l • segreAxisBlocks s P 0+z • segreAxisBlocks s 0 V+t • segreAxisBlocks s 0 Y := by
    cases s <;> funext i <;> fin_cases i <;> simp [T,segreAxisBlocks]
  change r*(d ⬝ᵥ segreFourValues (T+segreAxisBlocks s P Y))+w ⬝ᵥ T=_
  rw [show r*(d ⬝ᵥ segreFourValues (T+segreAxisBlocks s P Y))=d ⬝ᵥ (r • segreFourValues (T+segreAxisBlocks s P Y)) from by simp only [dotProduct_smul,smul_eq_mul],head,lin]
  change _=l*(w ⬝ᵥ segreAxisBlocks s P 0)+(z*(w ⬝ᵥ segreAxisBlocks s 0 V)+
    t*((d ⬝ᵥ segreRulingTensor s P V)+(w ⬝ᵥ segreAxisBlocks s 0 Y))+t*(t+1)*(d ⬝ᵥ segreRulingTensor s P Y)/z)
  simp only [dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

/-- The original scalar and transverse-point sum on the independent
common-factor fibre, with both endpoints on the open. -/
theorem segreSplitRuling_scalarChart [Fintype k] {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 4 × Vec k 4))
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (segreFourValues x))
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) (s : Bool) (P Y V : Vec k 2) (np : P≠0)
    (ind : segreRulingDet V Y≠0) (shift : (e h).2=segreAxisBlocks s P Y) (freq : normalCovector e l=segreRulingTensor s P V) :
    let c := segreRulingTwist s P Y V (e h).1 (tangentCovector e l)
    scalarPiece ψ F {x | segreFourValues (e x).2≠0} (fun _ _ a r ↦ a*r*(a+r)≠0) h l=
      (Fintype.card k:ℂ)^2 * ∑ v : k × k × k,if segreSplitRulingOpen v.1 v.2.1 v.2.2 then
        ψ (v.1*c 0+segreSplitRulingPhase (c 1) (c 2) (c 3) v.2.1 v.2.2) else 0 := by
  let c := segreRulingTwist s P Y V (e h).1 (tangentCovector e l)
  let keep (v : k × k × k) := segreSplitRulingOpen v.1 v.2.1 v.2.2
  let param (v : k × k × k) := splitRulingData s P Y V v.1 v.2.1 v.2.2
  let g (v : k × k × k) := v.1*c 0+segreSplitRulingPhase (c 1) (c 2) (c 3) v.2.1 v.2.2
  let phase (v : k × k × Vec k 4) := v.2.1*dot (e h).1 (segreFourValues (v.2.2+segreAxisBlocks s P Y))+dot (tangentCovector e l) v.2.2
  have eq : (∑ v : k × k × k,if keep v then ψ (g v) else 0)=
      ∑ v : k × k × Vec k 4, if splitRulingEndpoint s P Y V v then ψ (phase v) else 0 := by
    rw [←Finset.sum_filter,←Finset.sum_filter]
    apply Finset.sum_bij (fun v _ ↦ param v)
    · rintro ⟨u,z,t⟩ hit
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rulingData_valid s P Y V np ind u z t (Finset.mem_filter.mp hit).2⟩
    · rintro ⟨u,z,t⟩ _ ⟨L,D,T⟩ _ same
      obtain ⟨rfl,rfl,rfl⟩ := rulingData_inj s P Y V np ind u z t L D T same
      rfl
    · rintro ⟨a,r,x⟩ hit
      obtain ⟨u,z,t,on,value⟩ := rulingData_surj s P Y V np ind a r x (Finset.mem_filter.mp hit).2
      exact ⟨⟨u,z,t⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,on⟩,value⟩
    · rintro ⟨u,z,t⟩ hit
      obtain ⟨⟨nz,_,_⟩,_,plus,_⟩ := (Finset.mem_filter.mp hit).2
      exact congrArg ψ (rulingData_phase s P Y V (e h).1 (tangentCovector e l) u z t plus nz).symm
  let M := {x : Vec k 4 | segreFourValues x≠0}
  have orth := normalPair_sumCoordinatesOn F e M segreFourValues (fun _ ↦ (0:k))
    (fun a x ↦ (form a x).trans (add_zero _).symm) ψ nt h l
  let Q : ℂ := Fintype.card k
  have nz : Q≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change scalarPiece _ _ _ _ _ _=Q^2*_
  rw [show (∑ v : k × k × k, if keep v then ψ (g v) else 0)=_ from eq,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,splitRulingEndpoint,phase]
  have norm : Q⁻¹^2*Q^4=Q^2 := by field_simp
  convert orth using 1
  simp only [M,Set.mem_ofPred_eq,shift,freq,mul_zero,add_zero,zero_add,show (Fintype.card k:ℂ)⁻¹^2*(Fintype.card k:ℂ)^4=Q^2 from norm]
  congr 1
  apply Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)


/-- A nonconstant twist on either independent common-factor fibre
saves a full field factor in the original normalized scalar sum. -/
theorem segreSplitRuling_scalarPiece [Fintype k] {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 4 × Vec k 4))
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (segreFourValues x))
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) (s : Bool) (P Y V : Vec k 2) (np : P≠0)
    (ind : segreRulingDet V Y≠0) (shift : (e h).2=segreAxisBlocks s P Y) (freq : normalCovector e l=segreRulingTensor s P V)
    (nz : segreRulingTwist s P Y V (e h).1 (tangentCovector e l)≠0) :
    ‖scalarPiece ψ F {x | segreFourValues (e x).2≠0} (fun _ _ a r ↦ a*r*(a+r)≠0) h l‖≤10*(residueSize k)^4 := by
  let c := segreRulingTwist s P Y V (e h).1 (tangentCovector e l)
  have active : c 0≠0 ∨ c 1≠0 ∨ c 2≠0 ∨ c 3≠0 := by
    by_contra! z
    apply nz
    change c=0
    funext i;fin_cases i <;> first | exact z.1 | exact z.2.1 | exact z.2.2.1 | exact z.2.2.2
  have bound := segreSplitRuling_nonconstant ψ nt (c 0) (c 1) (c 2) (c 3) active
  rw [segreSplitRuling_scalarChart F e form ψ nt h l s P Y V np ind shift freq,norm_mul,norm_pow,Complex.norm_natCast]
  simp only [Fintype.sum_prod_type]
  let q := residueSize k
  exact (mul_le_mul_of_nonneg_left bound (sq_nonneg q)).trans_eq (by change q^2*(10*q^2)=10*q^4;ring)

theorem segreSplitRuling_scalarPiece_trivial [Fintype k] {n : ℕ} (F : Poly k n) (e : Vec k n ≃ₗ[k] (Vec k 4 × Vec k 4))
    (form : ∀ a x,eval (e.symm (a,x)) F=dot a (segreFourValues x))
    (ψ : AddChar k ℂ) (nt : ψ≠1) (h l : Vec k n) (s : Bool) (P Y V : Vec k 2) (np : P≠0)
    (ind : segreRulingDet V Y≠0) (shift : (e h).2=segreAxisBlocks s P Y) (freq : normalCovector e l=segreRulingTensor s P V) :
    ‖scalarPiece ψ F {x | segreFourValues (e x).2≠0} (fun _ _ a r ↦ a*r*(a+r)≠0) h l‖≤(residueSize k)^5 := by
  rw [segreSplitRuling_scalarChart F e form ψ nt h l s P Y V np ind shift freq,norm_mul,norm_pow,Complex.norm_natCast]
  let q := residueSize k
  have bound (K : k × k × k → Prop) [DecidablePred K] (g : k × k × k → k) :
      ‖∑ v, if K v then ψ (g v) else 0‖≤q^3 := (norm_sum_le ..).trans (by calc
    _ ≤ ∑ _ : k × k × k,(1:ℝ) := Finset.sum_le_sum fun v _ ↦ by split_ifs <;> simp [AddChar.norm_apply]
    _ = _ := by simp [q,residueSize];ring)
  exact (mul_le_mul_of_nonneg_left (bound _ _) (sq_nonneg q)).trans_eq (by ring)

end DimensionGrowth
