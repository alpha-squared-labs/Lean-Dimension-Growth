/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularInverseTrace
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightPairCentre

/-! Constancy of the actual regular phase of the nine-variable fourth-moment argument. Evaluating its
cleared polynomial identity on the deleted hyperplane recovers the
completed quadratic numerator at every binary input. -/
public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRegular
variable {K : Type} [Field K] [Infinite K]

private def binaryValue (B : Fin 6 → Poly K 2) (z : Vec K 2) : Vec K 6 := fun i ↦ eval z (B i)

private theorem clearCentre (A : Mat K 6) (B : Fin 6 → Poly K 2) (c : Poly K 3)
    (σ ρ p : K) (ns : σ≠0) (v : Vec K 6) (l : Vec K 3) (a : K) :
    (∀ t : Vec K 3, momentMask ρ p t →
      σ*eval t c + dot l t - quad A (σ • binaryValue B (fun i ↦ t i.succ)+v)/(σ*t 0)=a) ↔
    (∀ z : Vec K 2,quad A (σ • binaryValue B z+v)=0) ∧ (∀ t : Vec K 3,σ*eval t c+dot l t=a) := by
  constructor
  · intro flat
    let y : Poly K 3 := X 0
    let D := y*(y-C (ρ*p))*(y+C ((1-ρ)*p))
    let g (i : Fin 6) : Poly K 3 := C σ*rename Fin.succ (B i)+C (v i)
    let Q := ∑ i,g i*∑ j,C (A i j)*g j
    let P := C σ*c+linForm l-C a
    let N := C σ*y*P-Q
    have q (t : Vec K 3) : eval t Q=quad A (σ • binaryValue B (fun i ↦ t i.succ)+v) := by
      simp [Q,g,eval_rename,binaryValue,quad,dot,Matrix.mulVec,dotProduct,Function.comp_def]
    have atP (t : Vec K 3) : eval t P=σ*eval t c+dot l t-a := by simp [P,linForm,dot]
    have vanish : N*D=0 := MvPolynomial.funext fun t ↦ by
      rw [map_mul,map_zero]
      by_cases nz : eval t D≠0
      · have keep : momentMask ρ p t := by simpa [D,y,momentMask] using nz
        have nzY : t 0≠0 := fun h ↦ keep (by simp [h])
        have eq := flat t keep
        field_simp [ns,nzY] at eq
        apply mul_eq_zero_of_left
        simp only [N,map_sub,map_mul,eval_C,y,eval_X,atP,q]
        linear_combination eq
      · rw [not_ne_iff.mp nz,mul_zero]
    have minus (u : K) : y-C u≠0 := by
      intro h
      have := congrArg (eval (fun _ : Fin 3 ↦ u+1)) h
      simp [y] at this
    have plus (u : K) : y+C u≠0 := by simpa using minus (-u)
    have clear := (mul_eq_zero.mp vanish).resolve_right (mul_ne_zero (mul_ne_zero (X_ne_zero _) (minus _)) (plus _))
    have level (z : Vec K 2) : quad A (σ • binaryValue B z+v)=0 := by
      have e := congrArg (eval (Fin.cons (0:K) z)) clear
      simpa [N,y,q] using e
    have zeroQ : Q=0 := MvPolynomial.funext fun t ↦ (q t).trans ((level _).trans (map_zero _).symm)
    have identity : P=0 := (mul_eq_zero.mp (by simpa [N,zeroQ] using clear : C σ*y*P=0)).resolve_left
      (mul_ne_zero (C_ne_zero.mpr ns) (X_ne_zero _))
    exact ⟨level,fun t ↦ sub_eq_zero.mp (by rw [←atP,identity,map_zero])⟩
  · rintro ⟨level,linear⟩ t _
    rw [level,zero_div,sub_zero,linear]

private theorem radialCoefficients (r s u : K) (vanish : ∀ x : K,r*x^4+s*x^2+u=0) :
    r=0 ∧ s=0 ∧ u=0 := by
  let G : Polynomial K := Polynomial.C r*Polynomial.X^4+Polynomial.C s*Polynomial.X^2+Polynomial.C u
  have gone : G=0 := Polynomial.funext fun x ↦ by simpa [G] using vanish x
  have cf (i : ℕ) := congrArg (fun g : Polynomial K ↦ g.coeff i) gone
  exact ⟨by simpa [G] using cf 4,by simpa [G] using cf 2,by simpa [G] using cf 0⟩

private theorem cubic_linear (a b c : K) (vanish : ∀ x : K,a*x^3+b*x=c) :
    a=0 ∧ b=0 ∧ c=0 := by
  let G : Polynomial K := Polynomial.C a*Polynomial.X^3+Polynomial.C b*Polynomial.X-Polynomial.C c
  have gone : G=0 := Polynomial.funext fun x ↦ by simpa [G] using sub_eq_zero.mpr (vanish x)
  have cf (i : ℕ) := congrArg (fun g : Polynomial K ↦ g.coeff i) gone
  exact ⟨by simpa [G] using cf 3,by simpa [G] using cf 1,by simpa [G] using cf 0⟩

/-- The three deleted hyperplanes do not change the constancy test.
The six-variable form is evaluated at the translated half-frequency v.
The polar condition for all binary inputs is perpendicularity to their span. -/
theorem constantCriterion [NeZero (2:K)] (A : Mat K 6) (sym : A.IsSymm) (B : Fin 6 → Poly K 2)
    (hb : ∀ i,(B i).IsHomogeneous 2) (c : Poly K 3) (hc : c.IsHomogeneous 3)
    (σ ρ p : K) (ns : σ≠0) (v : Vec K 6) (l : Vec K 3) (a : K) :
    (∀ t : Vec K 3, momentMask ρ p t →
      σ*eval t c+dot l t-quad A (fun i ↦ σ*eval ![t 1,t 2] (B i)+v i)/(σ*t 0)=a) ↔
      c=0 ∧ l=0 ∧ a=0 ∧ quad A v=0 ∧
      ∀ z : Vec K 2,quad A (fun i ↦ eval z (B i))=0 ∧ dot (fun i ↦ eval z (B i)) (A *ᵥ v)=0 := by
  have pair (t : Vec K 3) : (![t 1,t 2] : Vec K 2)=(fun i ↦ t i.succ) := by funext i;fin_cases i <;> rfl
  simp_rw [pair]
  rw [show (∀ t : Vec K 3, momentMask ρ p t →
      σ*eval t c+dot l t-quad A (fun i ↦ σ*eval (fun j : Fin 2 ↦ t j.succ) (B i)+v i)/(σ*t 0)=a) ↔ _ from
    clearCentre A B c σ ρ p ns v l a]
  constructor
  · rintro ⟨level,linear⟩
    have coeffs (t : Vec K 3) : σ*eval t c=0 ∧ dot l t=0 ∧ a=0 := cubic_linear _ _ _ fun x ↦ by
      have h := linear (x • t)
      rw [hc.eval_smul] at h
      change σ*(x^3*eval t c)+(l ⬝ᵥ (x • t))=a at h
      rw [dotProduct_smul,smul_eq_mul] at h
      change _+ (l ⬝ᵥ t)*_=_
      linear_combination h
    have levels (z : Vec K 2) : (σ^2)*quad A (binaryValue B z)=0 ∧
        (2*σ)*dot (binaryValue B z) (A *ᵥ v)=0 ∧ quad A v=0 := by
      apply radialCoefficients
      intro x
      have vscale : binaryValue B (x • z)=x^2 • binaryValue B z :=
        funext fun i ↦ (hb i).eval_smul x z
      have h := level (x • z)
      rw [vscale,smul_smul,Pencil.quad_expand A sym] at h
      linear_combination h
    refine ⟨MvPolynomial.funext fun t ↦ ((mul_eq_zero.mp (coeffs t).1).resolve_left ns).trans (map_zero _).symm,?_,
      (coeffs 0).2.2,(levels 0).2.2,fun z ↦ ⟨(mul_eq_zero.mp (levels z).1).resolve_left (pow_ne_zero _ ns),
        (mul_eq_zero.mp (levels z).2.1).resolve_left (mul_ne_zero (NeZero.ne (2:K)) ns)⟩⟩
    exact funext fun i ↦ (dotProduct_single_one l i).symm.trans (coeffs (Pi.single i 1)).2.1
  · rintro ⟨rfl,rfl,rfl,isotropic,orth⟩
    refine ⟨fun z ↦ ?_,by simp [dot]⟩
    rw [Pencil.quad_expand A sym,(show quad A (binaryValue B z)=0 from (orth z).1),
      (show dot (binaryValue B z) _=0 from (orth z).2),isotropic]
    ring

/-- The criterion on the exact geometric phase used by the `Claim.detectTopWeight` trace.
It holds at every geometric frequency on the same three hyperplane
complements as the physical scalar pair. -/
theorem phaseConstantCriterion {k : Type} [Field k] [NeZero (2:Alg k)]
    (A : Mat k 6) (sym : A.IsSymm) (B : Fin 6 → Poly k 2) (hb : ∀ i,(B i).IsHomogeneous 2)
    (c : Poly k 3) (hc : c.IsHomogeneous 3) (σ ρ p : k) (ns : σ≠0)
    (w : Vec (Alg k) (6+3)) (a : Alg k) :
    let Z := phase A B c σ ρ p
    let η := algebraMap k (Alg k)
    let v := front (n:=3) w
    (∀ t∈Z.domain w,Z.value w t=a) ↔ c=0 ∧ back (m:=6) w=0 ∧ a=0 ∧ quad (A.map η) v=0 ∧
      ∀ z : Vec (Alg k) 2,quad (A.map η) (fun i ↦ eval₂Hom η z (B i))=0 ∧
        dot (fun i ↦ eval₂Hom η z (B i)) ((A.map η) *ᵥ v)=0 := by
  intro Z η v
  have test := constantCriterion (A.map η) (sym.map η) (fun i ↦ geometric (B i))
    (fun i ↦ (hb i).map η) (geometric c) (hc.map η) (η σ) (η ρ) (η p) ((map_ne_zero η).mpr ns)
    v (back (m:=6) w) a
  have inj : geometric c=0 ↔ c=0 := map_eq_zero_iff _ (MvPolynomial.map_injective η η.injective)
  rw [inj] at test
  simp only [geometric,eval_map] at test
  exact test

omit [Infinite K] in
private theorem denseCoefficients (U : Set K) (inf : U.Infinite) (a b c : K)
    (vanish : ∀ u∈U,a+b*u+c*u^2=0) : a=0 ∧ b=0 := by
  let G : Polynomial K := Polynomial.C a+Polynomial.C b*Polynomial.X+Polynomial.C c*Polynomial.X^2
  have zero : G=0 := G.eq_zero_of_infinite_isRoot (inf.mono fun u hu ↦ by
    change G.eval u=0
    simpa [G] using vanish u hu)
  have cf (i : ℕ) := congrArg (fun g : Polynomial K ↦ g.coeff i) zero
  exact ⟨by simpa [G] using cf 0,by simpa [G] using cf 1⟩

/-- A dense set of scales forces the frequency equations at scale zero
and also the vanishing of the entire normal slope. The endpoint deletions
may vary with the chosen pair representing each scale. -/
theorem denseScaleEquations [NeZero (2:K)] (A : Mat K 6) (sym : A.IsSymm) (B : Fin 6 → Poly K 2)
    (hb : ∀ i,(B i).IsHomogeneous 2) (c : Poly K 3) (hc : c.IsHomogeneous 3)
    (p : K) (v d : Vec K 6) (l g : Vec K 3) (U : Set K) (inf : U.Infinite)
    (flat : ∀ u∈U,∃ σ ρ a : K, σ≠0 ∧ σ*ρ*(1-ρ)=u ∧ ∀ t : Vec K 3, momentMask ρ p t →
      σ*eval t c+dot (l+u • g) t-quad A (fun i ↦ σ*eval ![t 1,t 2] (B i)+(v+u • d) i)/(σ*t 0)=a) :
    c=0 ∧ l=0 ∧ g=0 ∧ quad A v=0 ∧
    ∀ z : Vec K 2,quad A (fun i ↦ eval z (B i))=0 ∧ dot (fun i ↦ eval z (B i)) (A *ᵥ v)=0 := by
  have atScale (u : K) (hu : u∈U) :
      c=0 ∧ l+u • g=0 ∧ quad A (v+u • d)=0 ∧
      ∀ z : Vec K 2,quad A (fun i ↦ eval z (B i))=0 ∧ dot (fun i ↦ eval z (B i)) (A *ᵥ (v+u • d))=0 := by
    obtain ⟨σ,ρ,a,ns,_,constant⟩ := flat u hu
    obtain ⟨cz,lz,_,vz,orth⟩ := (constantCriterion A sym B hb c hc σ ρ p ns _ _ a).mp constant
    exact ⟨cz,lz,vz,orth⟩
  obtain ⟨u₀,h₀⟩ := inf.nonempty
  have coords (i : Fin 3) : l i=0 ∧ g i=0 := denseCoefficients U inf _ _ 0 fun u hu ↦ by
    simpa [mul_comm] using congrFun (atScale u hu).2.1 i
  have isotropic := denseCoefficients U inf (quad A v) (2*dot d (A *ᵥ v)) (quad A d) fun u hu ↦ by
    have h := (atScale u hu).2.2.1
    rw [add_comm,Pencil.quad_expand A sym] at h
    linear_combination h
  refine ⟨(atScale u₀ h₀).1,funext (fun i ↦ (coords i).1),funext (fun i ↦ (coords i).2),isotropic.1,?_⟩
  intro z
  let b := fun i ↦ eval z (B i)
  refine ⟨((atScale u₀ h₀).2.2.2 z).1,(denseCoefficients U inf (dot b (A *ᵥ v)) (dot b (A *ᵥ d)) 0 ?_).1⟩
  intro u hu
  have h := ((atScale u hu).2.2.2 z).2
  change b ⬝ᵥ (A *ᵥ (v+u • d))=0 at h
  rw [mulVec_add,mulVec_smul,dotProduct_add,dotProduct_smul,smul_eq_mul] at h
  change b ⬝ᵥ (A *ᵥ v)+(b ⬝ᵥ (A *ᵥ d))*u+0*u^2=0
  simpa [mul_comm u] using h

omit [Infinite K] in
/-- When the residual cubic vanishes, the first component of the normal
gradient on the actual displacement equals the original nondegenerate
quadratic form on its tangent part. -/
theorem transverseGradient [NeZero (2:K)] [NeZero (3:K)] {F : Poly K (6+3)} (hom : F.IsHomogeneous 3)
    (M : Mat K 6) (B : Fin 6 → Poly K 2)
    (model : ∀ x t,eval (Fin.append x t) F=t 0*quad M x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x)
    (h : Vec K (6+3)) : back (m:=6) (gradientAt F h) 0=quad M (front (n:=3) h) := by
  let x := front (n:=3) h
  let t := back (m:=6) h
  let e : Vec K 3 := Pi.single 0 1
  let z := Fin.append (0:Vec K 6) e
  have eqh : Fin.append x t=h := Fin.append_castAdd_natAdd
  have plus : h+z=Fin.append x (t+e) := by
    rw [←eqh];funext j;cases j using Fin.addCases (m:=6) (n:=3) <;> simp [z,-Fin.natAdd_eq_addNat]
  have minus : h-z=Fin.append x (t-e) := by
    rw [←eqh];funext j;cases j using Fin.addCases (m:=6) (n:=3) <;> simp [z,-Fin.natAdd_eq_addNat]
  have val := MovingEightPair.cubic_direction_difference hom h z
  have zero : eval z F=0 := by simp [z,model,quad,dot]
  rw [plus,minus,model,model,zero,show dot z (gradientAt F h)=dot (gradientAt F h) z from dotProduct_comm ..] at val
  change _=2*(0+dot (gradientAt F h) (Fin.append (0:Vec K 6) e)) at val
  rw [dot_append (s:=6) (b:=3),show dot (front (n:=3) (gradientAt F h)) 0=0 from dotProduct_zero _,
    show dot (back (m:=6) (gradientAt F h)) e=back (m:=6) (gradientAt F h) 0 from dotProduct_single_one _ _] at val
  have e₀ : e 0=1 := Pi.single_eq_same ..
  have e₁ : e 1=0 := Pi.single_eq_of_ne (by decide) _
  have e₂ : e 2=0 := Pi.single_eq_of_ne (by decide) _
  simp only [Pi.add_apply,Pi.sub_apply,e₀,e₁,e₂,add_zero,sub_zero,zero_add] at val
  apply mul_left_cancel₀ (NeZero.ne (2:K))
  change 2*back (m:=6) (gradientAt F h) 0=2*quad M x
  linear_combination -val

/-- Before scalar projection, infinitely many scales with constant regular
phase force the original displacement quadric and all frequency equations
at scale zero, on the original gradient line of the nine-variable cubic. -/
theorem denseOriginalEquations [NeZero (2:K)] [NeZero (3:K)]
    {F : Poly K (6+3)} (hom : F.IsHomogeneous 3) (M : Mat K 6) (sym : M.IsSymm)
    (B : Fin 6 → Poly K 2) (hb : ∀ i,(B i).IsHomogeneous 2) (c : Poly K 3) (hc : c.IsHomogeneous 3)
    (model : ∀ x t,eval (Fin.append x t) F=t 0*quad M x+2*dot (fun i ↦ eval ![t 1,t 2] (B i)) x+eval t c)
    (h w : Vec K (6+3)) (U : Set K) (inf : U.Infinite) :
    let p := back (m:=6) h 0
    let v := (2:K)⁻¹ • front (n:=3) w
    let d := (2:K)⁻¹ • front (n:=3) (gradientAt F h)
    let l := back (m:=6) w
    let g := back (m:=6) (gradientAt F h)
    (∀ u∈U,∃ σ ρ a : K, σ≠0 ∧ σ*ρ*(1-ρ)=u ∧ ∀ t : Vec K 3, momentMask ρ p t →
      σ*eval t c+dot (l+u • g) t-quad M⁻¹ (fun i ↦ σ*eval ![t 1,t 2] (B i)+(v+u • d) i)/(σ*t 0)=a) →
    c=0 ∧ l=0 ∧ g=0 ∧ quad M (front (n:=3) h)=0 ∧ quad M⁻¹ v=0 ∧
      ∀ z : Vec K 2,quad M⁻¹ (fun i ↦ eval z (B i))=0 ∧ dot (fun i ↦ eval z (B i)) (M⁻¹ *ᵥ v)=0 := by
  intro p v d l g flat
  obtain ⟨cz,lz,gz,isotropic,orth⟩ := denseScaleEquations M⁻¹ sym.inv B hb c hc p v d l g U inf flat
  have test := transverseGradient hom M B (fun x t ↦ by simpa [cz] using model x t) h
  exact ⟨cz,lz,gz,test.symm.trans (congrFun gz 0),isotropic,orth⟩

end DimensionGrowth.NineRegular
