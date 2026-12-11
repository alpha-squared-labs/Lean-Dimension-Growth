/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarMoment
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreScalarChange
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeCubicPhase
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! The complete nonopposite transform in the moving-pencil count in eight effective variables. In
adapted coordinates the first three variables are the free coefficients and the remaining five are
the two normal coordinates, the scalar ξ and the binary pencil variables. -/

@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.MovingEightPair

variable {k : Type} [Field k]

def normal (y : Vec k 5) : Vec k 2 := ![y 0,y 1]

def output (b : Fin 2 → Poly k 2) (H : Poly k 2) (y : Vec k 5) : Vec k 3 :=
  ![y 0*y 2 + eval (normal y) (b 0), y 1*y 2 + eval (normal y) (b 1), eval (normal y) H]

def remainder (P : Pencil k 2) (y : Vec k 5) : k :=
  let t := normal y
  let z : Vec k 2 := ![y 3,y 4]
  quad (P.matrix t) z + dot (fun i ↦ eval t (P.b i)) z + eval t P.C

def onOpen (P : Pencil k 2) (H : Poly k 2) (y : Vec k 5) : Prop :=
  y 2 ≠ 0 ∧ eval (normal y) H ≠ 0 ∧ (P.matrix (normal y)).det ≠ 0

variable [NeZero (2:k)] [NeZero (3:k)]

/-- Symmetric differences of a cubic recover its directional derivative and
the value in the direction itself, over the finite ground field. -/
theorem cubic_direction_difference {n : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3) (h z : Vec k n) :
    eval (h+z) F - eval (h-z) F = 2*(eval z F + dot z (gradientAt F h)) := by
  have even : eval (-z) (polar F h) = eval z (polar F h) := by
    simpa using (cubicPolar_homogeneous hom h).eval_smul (-1:k) z
  have odd : eval (-z) F = -eval z F := by simpa [pow_succ] using hom.eval_smul (-1:k) z
  have neg : polar F (-z) = -polar F z := by simp [polar,Finset.sum_neg_distrib]
  rw [sub_eq_add_neg (a:=h),cubicResidue_addPolars hom h z,cubicResidue_addPolars hom h (-z),
    neg,map_neg,even,odd,eval_polar_eq_dot_gradient]
  ring

/-- The first three entries of the gradient are the actual three quadratic outputs. -/
theorem gradient_front {F : Poly k 8} (hom : F.IsHomogeneous 3) (P : Pencil k 2)
    (b : Fin 2 → Poly k 2) (H : Poly k 2) (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ a y, eval (Fin.append a y) F = dot a (output b H y)+remainder P y) (h : Vec k 8) :
    front (n:=5) (gradientAt F h) = output b H (back (m:=3) h) := by
  let c := front (n:=5) h
  let p : Vec k 5 := back (m:=3) h
  have hEq : Fin.append c p=h := Fin.append_castAdd_natAdd
  have bz (i) : eval (0 : Vec k 2) (b i)=0 := by simpa using (hb i).eval_smul (0:k) 0
  have hz : eval (0 : Vec k 2) H=0 := by simpa using hH.eval_smul (0:k) 0
  have cz : eval (0 : Vec k 2) P.C=0 := by simpa using P.cubic.eval_smul (0:k) 0
  simp at bz hz cz
  have normalZero : normal (0 : Vec k 5)=0 := by funext i; fin_cases i <;> rfl
  have outZero : output b H 0=0 := by
    funext i; fin_cases i <;> simp [output,normalZero,bz,hz]
  have zz : (![ (0:k),0] : Vec k 2)=0 := by funext i; fin_cases i <;> rfl
  have tailZero : remainder P 0=0 := by simp [remainder,normalZero,zz,quad,dot,cz]
  funext i
  let a : Vec k 3 := Pi.single i 1
  let z := Fin.append a (0 : Vec k 5)
  have plus : h+z=Fin.append (c+a) p := by
    rw [←hEq]; funext j; cases j using Fin.addCases (m:=3) (n:=5) <;> simp [z]
  have minus : h-z=Fin.append (c-a) p := by
    rw [←hEq]; funext j; cases j using Fin.addCases (m:=3) (n:=5) <;> simp [z]
  have val := cubic_direction_difference hom h z
  have zval : eval z F=0 := by
    rw [show z=Fin.append a 0 from rfl,model,outZero,tailZero]; simp [dot]
  rw [plus,minus,model,model,zval,show dot z (gradientAt F h)=dot (gradientAt F h) z from dotProduct_comm ..] at val
  change _ = 2*(0+dot (gradientAt F h) (Fin.append a (0 : Vec k 5))) at val
  simp only [dot_append (s:=3) (b:=5),zero_add,show dot (back (m:=3) (n:=5) (gradientAt F h)) 0=0 from dotProduct_zero _,add_zero] at val
  change (c+a) ⬝ᵥ _ + _ - ((c-a) ⬝ᵥ _ + _) = 2*(front (n:=5) (gradientAt F h) ⬝ᵥ a) at val
  simp only [add_dotProduct,sub_dotProduct,a,single_dotProduct,dotProduct_single,one_mul,mul_one] at val
  apply mul_left_cancel₀ (NeZero.ne (2:k))
  linear_combination -val

/-- The residual phase in the five centre variables. -/
def phase (F : Poly k 8) (P : Pencil k 2) (h l : Vec k 8) (U ρ : k) (y : Vec k 5) : k :=
  U/(ρ*(1-ρ))*remainder P y + dot (l+U • gradientAt F h) (Fin.append (0 : Vec k 3) y) +
    (U*eval h F - ρ*(2*U*eval h F+dot l h))

def compatible (b : Fin 2 → Poly k 2) (H : Poly k 2) (h l : Vec k 8) (U ρ : k) (y : Vec k 5) : Prop :=
  (U/(ρ*(1-ρ))) • output b H y + U • output b H (back (m:=3) h) = -front (n:=5) l

variable [Fintype k]

def centreTerm (ψ : AddChar k ℂ) (F : Poly k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2)
    (H : Poly k 2) (h l : Vec k 8) (U ρ : k) (y : Vec k 5) : ℂ :=
  let p : Vec k 5 := back (m:=3) h
  if (onOpen P H (y-ρ • p) ∧ onOpen P H (y+(1-ρ) • p)) ∧ compatible b H h l U ρ y then
    ψ (phase F P h l U ρ y) else 0


/-- Each nonopposite scalar pair, after translation and summation over the
three free coefficients. Both original endpoint conditions survive. -/
theorem fixed_pair (ψ : AddChar k ℂ) (nt : ψ ≠ 1) {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ a y, eval (Fin.append a y) F = dot a (output b H y)+remainder P y)
    (h l : Vec k 8) (U ρ : k) (r0 : ρ ≠ 0) (r1 : ρ ≠ 1) :
    phaseSum ψ {x : Vec k 8 | onOpen P H (back (m:=3) x) ∧ onOpen P H (back (m:=3) (x+h))}
      (fun x ↦ (U/ρ)*eval x F+(U/(1-ρ))*eval (x+h) F+dot l x) =
      (Fintype.card k:ℂ)^3 * ∑ y : Vec k 5, centreTerm ψ F P b H h l U ρ y := by
  classical
  let σ := U/(ρ*(1-ρ))
  let p : Vec k 5 := back (m:=3) h
  let v : Vec k 3 := front (n:=5) l
  let f := l+U • gradientAt F h
  let coeff (y : Vec k 5) := σ • output b H y+U • output b H p+v
  have s₁ : U/ρ=(1-ρ)*σ := by dsimp [σ]; field_simp [sub_ne_zero.mpr r1.symm]
  have s₂ : U/(1-ρ)=ρ*σ := by dsimp [σ]; field_simp [sub_ne_zero.mpr r1.symm]
  have sc : σ*ρ*(1-ρ)=U := by dsimp [σ]; field_simp [sub_ne_zero.mpr r1.symm]
  have head : front (m:=3) (n:=5) f = v+U • output b H p := by
    change front (n:=5) l + U • front (n:=5) (gradientAt F h) = _
    rw [gradient_front hom P b H hb hH model]
  have id (a : Vec k 3) (y : Vec k 5) :
      let x := Fin.append a y
      (U/ρ)*eval (x-ρ • h) F+(U/(1-ρ))*eval (x+(1-ρ) • h) F+dot l (x-ρ • h) =
        dot (coeff y) a + phase F P h l U ρ y := by
    intro x
    rw [s₁,s₂,cubicRegularPair_centre hom,sc]
    change σ*eval (Fin.append a y) F+dot f (Fin.append a y)+_ = _
    rw [model,dot_append (s:=3) (b:=5),head]
    change _ = (σ • output b H y+U • output b H p+v) ⬝ᵥ a +
      (σ*remainder P y + dot f (Fin.append (0 : Vec k 3) y) + _)
    rw [dot_append (s:=3) (b:=5),show dot (front (n:=5) f) 0=0 from dotProduct_zero _,zero_add]
    simp only [show ∀ x z : Vec k 3, dot x z = x ⬝ᵥ z from fun _ _ ↦ rfl,
      add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm a (output b H y)]
    ring
  have plus (z : Vec k 8) : z-ρ • h+h=z+(1-ρ) • h := by rw [sub_smul,one_smul]; abel
  have cut (a : Vec k 3) (y : Vec k 5) :
      (onOpen P H (back (m:=3) (Fin.append a y-ρ • h)) ∧
        onOpen P H (back (m:=3) (Fin.append a y+(1-ρ) • h))) ↔
      (onOpen P H (y-ρ • p) ∧ onOpen P H (y+(1-ρ) • p)) := by
    have tail : back (m:=3) (Fin.append a y)=y := funext (Fin.append_right a y)
    change (onOpen P H (back (m:=3) (Fin.append a y)-ρ • p) ∧
      onOpen P H (back (m:=3) (Fin.append a y)+(1-ρ) • p)) ↔ _
    rw [tail]
  unfold phaseSum
  rw [←(Equiv.subRight (ρ • h)).sum_comp,←(Fin.appendEquiv (α:=k) 3 5).sum_comp,
    Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have pack (a : Vec k 3) : (Fin.appendEquiv (α:=k) 3 5) (a,y)=Fin.append a y := rfl
  simp only [pack,Equiv.subRight_apply,Set.mem_ofPred_eq,plus,cut,id]
  by_cases keep : onOpen P H (y-ρ • p) ∧ onOpen P H (y+(1-ρ) • p)
  · simp only [ite_eq_left keep,AddChar.map_add_eq_mul,←Finset.sum_mul,sum_char_dot ψ nt]
    have ok : coeff y=0 ↔ compatible b H h l U ρ y := add_eq_zero_iff_eq_neg
    by_cases live : compatible b H h l U ρ y
    · rw [ite_eq_left (ok.mpr live)]
      rw [centreTerm,ite_eq_left ⟨keep,live⟩]
    · rw [ite_eq_right (mt ok.mp live),centreTerm,ite_eq_right (fun test ↦ live test.2),mul_zero,zero_mul]
  · rw [centreTerm,ite_eq_right (fun test ↦ keep test.1),mul_zero]
    simp only [ite_eq_right keep,Finset.sum_const_zero]


/-- All original nonopposite scalars and both original masks in an adapted
residue-field frame. The normalization q⁻² times the three orthogonality
factors gives precisely q. The frequencies are transported by the transpose. -/
theorem original_eq_centre {f t : ℕ} (E : Endpoint k 8 f t) (cube : E.F.IsHomogeneous 3)
    (e : Vec k 8 ≃ₗ[k] Vec k 8) (P : Pencil k 2) (b : Fin 2 → Poly k 2) (H : Poly k 2)
    (hb : ∀ i, (b i).IsHomogeneous 2) (hH : H.IsHomogeneous 2)
    (model : ∀ a y, eval (e (Fin.append a y)) E.F = dot a (output b H y)+remainder P y)
    (mask : ∀ x, geomGrid E.openSet (e x) ↔ onOpen P H (back (m:=3) x))
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (h l : Vec k 8) :
    let F := linearPullback e.toLinearMap E.F
    let p := e.symm h
    let w := quotientFourierFrequency e.toLinearMap l
    E.original ψ h l true = (Fintype.card k:ℂ) *
      ∑ U ∈ Finset.univ.filter (fun u : k ↦ u ≠ 0), ∑ ρ ∈ quadricZeroCentreRatios k,
        ∑ y : Vec k 5, centreTerm ψ F P b H p w U ρ y := by
  classical
  intro F p w
  let q : ℂ := Fintype.card k
  let S := {x : Vec k 8 | onOpen P H (back (m:=3) x) ∧ onOpen P H (back (m:=3) (x+p))}
  let slice (a r : k) := phaseSum ψ S (fun x ↦ a*eval x F+r*eval (x+p) F+dot w x)
  have form (a y) : eval (Fin.append a y) F=dot a (output b H y)+remainder P y :=
    (eval_linearPullback _ _ _).trans (model a y)
  have shift (x : Vec k 8) : e x+h = e (x+p) := by simp [p]
  have ground (a r : k) : phaseSum ψ {x : Vec k 8 | geomGrid E.openSet x ∧ geomGrid E.openSet (x+h)}
      (fun x ↦ a*eval x E.F+r*eval (x+h) E.F+dot l x) = slice a r := by
    unfold slice phaseSum
    rw [←e.toEquiv.sum_comp]
    apply Finset.sum_congr rfl
    intro x _
    simp only [LinearEquiv.coe_toEquiv,Set.mem_ofPred_eq,shift,mask,S,F,eval_linearPullback,
      w,quotientFourierFrequency_dot,LinearEquiv.coe_toLinearMap]
  have orig : E.original ψ h l true = q⁻¹^2 * ∑ a : k, ∑ r : k,
      if a*r*(a+r)≠0 then slice a r else 0 := by
    unfold Endpoint.original
    simp only [ite_true,true_implies,show (Fintype.card k:ℂ)^(-2:ℤ)=q⁻¹^2 by
      rw [_root_.zpow_neg,zpow_ofNat,inv_pow]]
    apply congrArg (q⁻¹^2*·)
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    have ok : scalars true a r ↔ a*r*(a+r)≠0 := by simp [scalars,and_assoc]
    exact if_congr ok (ground a r) rfl
  have changeScalars := quadricZeroCentre_scalarChangeOn (k:=k) (fun _ ↦ True) slice
  simp only [and_true] at changeScalars
  rw [orig,changeScalars]
  have one (U : k) (ρ : k) (hr : ρ ∈ quadricZeroCentreRatios k) :
      slice (U/ρ) (U/(1-ρ)) = q^3 * ∑ y : Vec k 5, centreTerm ψ F P b H p w U ρ y :=
    fixed_pair ψ nt (homogeneous_linearPullback _ cube) P b H hb hH form p w U ρ
      (Finset.mem_filter.mp hr).2.1 (Finset.mem_filter.mp hr).2.2
  have all (U : k) : (∑ ρ ∈ quadricZeroCentreRatios k, slice (U/ρ) (U/(1-ρ))) =
      q^3 * ∑ ρ ∈ quadricZeroCentreRatios k, ∑ y : Vec k 5, centreTerm ψ F P b H p w U ρ y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (one U)
  simp_rw [all,←Finset.mul_sum]
  rw [←mul_assoc]
  have nq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  congr 1
  change q⁻¹^2*q^3=q
  field_simp

end DimensionGrowth.MovingEightPair
