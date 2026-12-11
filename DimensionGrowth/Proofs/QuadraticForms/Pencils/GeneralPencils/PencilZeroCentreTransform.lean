/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularPencilCentre
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreScalarChange
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightZeroCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! The zero normal barycentre of the original nonopposite transform in
arbitrary tangent dimension. Tangential orthogonality and both endpoint masks are retained
when the original scalar pair is reindexed by its scale and ratio. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.Pencil.ZeroCentre
open SixRegularPencil
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

def regularMember (P : Pencil k m) (t : Vec k 2) : Prop := (P.matrix t).det≠0

def zeroPiece (ψ : AddChar k ℂ) (F : Poly k (m+2)) (P : Pencil k m) (h w : Vec k (m+2)) : ℂ :=
  scalarPiece ψ F {x | regularMember P (back (m:=m) (n:=2) x)}
    (fun h x b r ↦ b*r*(b+r)≠0 ∧ back (m:=m) (n:=2) (x+(r/(b+r)) • h)=0) h w

/-- Disjointly partition the two-endpoint mask in the original scalar pair. -/
theorem split_nonopposite (ψ : AddChar k ℂ) (F : Poly k (m+2)) (P : Pencil k m) (h w : Vec k (m+2)) :
    let S := {x | regularMember P (back (m:=m) (n:=2) x)}
    scalarPiece ψ F S (fun _ _ b r ↦ b*r*(b+r)≠0) h w =
      zeroPiece ψ F P h w + scalarPiece ψ F S
        (fun h x b r ↦ b*r*(b+r)≠0 ∧ back (m:=m) (n:=2) (x+(r/(b+r)) • h)≠0) h w := by
  intro S
  unfold zeroPiece scalarPiece phaseSum
  rw [←mul_add]
  apply congrArg (_ * ·)
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases zero : back (m:=m) (n:=2) (x+(r/(b+r)) • h)=0 <;> simp [zero,S]

def scaleTerm (ψ : AddChar k ℂ) (F : Poly k (m+2)) (h w : Vec k (m+2)) (u : k) : ℂ :=
  if front (m:=m) (n:=2) w+u • front (m:=m) (n:=2) (gradientAt F h)=0 then
    ψ (u*eval h F) * MovingEightZeroCentre.punctured ψ (-(2*u*eval h F+dot w h)) 0 1
  else 0

private theorem zeroSlice [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    {F : Poly k (m+2)} (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (M : Vec k 2 → Prop) (radial : ∀ (c : k),c≠0 → ∀ t,M (c • t) ↔ M t)
    (h w : Vec k (m+2)) {u ρ : k} (nu : u≠0) (nr : ρ≠0) (no : ρ≠1) :
    let b := u/ρ
    let r := u/(1-ρ)
    phaseSum ψ {x | appendMask {x | M (back (m:=m) (n:=2) x)} h x ∧ back (m:=m) (n:=2) (x+(r/(b+r)) • h)=0}
      (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)=
        if M (back (m:=m) (n:=2) h) ∧ front (m:=m) (n:=2) w+u • front (m:=m) (n:=2) (gradientAt F h)=0 then
          (Fintype.card k:ℂ)^m*(ψ (u*eval h F)*ψ (-(2*u*eval h F+dot w h)*ρ)) else 0 := by
  intro b r
  obtain ⟨_,_,ratio⟩ := quadricZeroCentre_scalar_inverse u ρ nu nr no
  change r/(b+r)=ρ at ratio
  let σ := u/(ρ*(1-ρ))
  have den : 1-ρ≠0 := sub_ne_zero.mpr no.symm
  have sb : (1-ρ)*σ=b := by dsimp [σ,b]; field_simp
  have sr : ρ*σ=r := by dsimp [σ,r]; field_simp
  have sc : σ*ρ*(1-ρ)=u := by dsimp [σ]; field_simp
  let p := back (m:=m) (n:=2) h
  let f := w+u • gradientAt F h
  let phase := u*(1-2*ρ)*eval h F-ρ*dot w h
  have diff (x : Vec k (m+2)) : x-ρ • h+h=x+(1-ρ) • h := by rw [sub_smul,one_smul]; abel
  have masks (x : Vec k (m+2)) (z : back (m:=m) (n:=2) x=0) :
      appendMask {a | M (back (m:=m) (n:=2) a)} h (x-ρ • h) ↔ M p := by
    change (M (back (m:=m) (n:=2) x-ρ • p) ∧ M (back (m:=m) (n:=2) (x-ρ • h+h))) ↔ _
    rw [diff]
    change (M (back (m:=m) (n:=2) x-ρ • p) ∧ M (back (m:=m) (n:=2) x+(1-ρ) • p)) ↔ _
    simp [z,←neg_smul,radial _ (neg_ne_zero.mpr nr),radial _ den]
  have reindex : phaseSum ψ {x | appendMask {x | M (back (m:=m) (n:=2) x)} h x ∧
      back (m:=m) (n:=2) (x+(r/(b+r)) • h)=0} (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)=
      ∑ x : Vec k (m+2), if M p ∧ back (m:=m) (n:=2) x=0 then ψ (σ*eval x F+dot f x+phase) else 0 := by
    unfold phaseSum
    rw [←Equiv.sum_comp (Equiv.subRight (ρ • h))]
    apply sum_congr rfl
    intro x _
    simp only [Equiv.subRight_apply,Set.mem_ofPred_eq,ratio,sub_add_cancel]
    by_cases z : back (m:=m) (n:=2) x=0
    · simp only [z,and_true,masks x z]
      split_ifs
      · rw [diff,←sb,←sr,cubicRegularPair_centre hom,sc]
      · rfl
    · simp [z]
  have zeroF (a : Vec k m) : eval (Fin.append a (0:Vec k 2)) F=0 := by
    have bz (i) : eval (0:Vec k 2) (P.b i)=0 := by simpa using (P.bquad i).eval_smul (0:k) 0
    have cz : eval (0:Vec k 2) P.C=0 := by simpa using P.cubic.eval_smul (0:k) 0
    simp at bz cz
    simp [model,quad,Pencil.matrix,dot,bz,cz]
  rw [reindex,←(Fin.appendEquiv (α:=k) m 2).sum_comp,Fintype.sum_prod_type]
  have appl (a : Vec k m) (t : Vec k 2) : (Fin.appendEquiv (α:=k) m 2) (a,t)=Fin.append a t := rfl
  have tl (a : Vec k m) (t : Vec k 2) : back (m:=m) (n:=2) (Fin.append a t)=t := funext fun j ↦ Fin.append_right ..
  by_cases reg : M p
  swap
  · simp [appl,tl,reg,p] at *
  simp only [appl,tl,reg,true_and,Finset.sum_ite_eq',Finset.mem_univ,ite_true,zeroF,mul_zero,zero_add]
  have value (a : Vec k m) : dot f (Fin.append a (0:Vec k 2))=dot (front (m:=m) (n:=2) f) a := by
    rw [dot_append (s:=m) (b:=2),show dot (back (m:=m) (n:=2) f) 0=0 from dotProduct_zero _,add_zero]
  have char : ψ phase = ψ (u*eval h F)*ψ (-(2*u*eval h F+dot w h)*ρ) := by
    rw [←AddChar.map_add_eq_mul]; congr 1; dsimp [phase]; ring
  simp_rw [value,AddChar.map_add_eq_mul]
  rw [←Finset.sum_mul,sum_char_dot ψ nt,char]
  change (if front (m:=m) (n:=2) w+u • front (m:=m) (n:=2) (gradientAt F h)=0 then _ else _) * _ = _
  split_ifs <;> simp_all [p]

/-- A homogeneous normal endpoint mask is constant along the two nonzero
normal multiples of the displacement at zero barycentre. -/
theorem zeroPieceOn_formula (size : 2≤m) [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    {F : Poly k (m+2)} (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (M : Vec k 2 → Prop) (radial : ∀ (c : k),c≠0 → ∀ t,M (c • t) ↔ M t)
    (h w : Vec k (m+2)) :
    scalarPiece ψ F {x | M (back (m:=m) (n:=2) x)}
      (fun h x b r ↦ b*r*(b+r)≠0 ∧ back (m:=m) (n:=2) (x+(r/(b+r)) • h)=0) h w=if M (back (m:=m) (n:=2) h) then
      (Fintype.card k:ℂ)^(m-2) * ∑ u ∈ univ.filter (·≠0),scaleTerm ψ F h w u else 0 := by
  let S := {x : Vec k (m+2) | M (back (m:=m) (n:=2) x)}
  let slice (b r : k) := phaseSum ψ {x | appendMask S h x ∧ back (m:=m) (n:=2) (x+(r/(b+r)) • h)=0}
    (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)
  have orig (b r : k) : phaseSum ψ {x | appendMask S h x ∧ b*r*(b+r)≠0 ∧ back (m:=m) (n:=2) (x+(r/(b+r)) • h)=0}
      (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)=if b*r*(b+r)≠0 then slice b r else 0 := by
    by_cases good : b*r*(b+r)≠0 <;> simp [phaseSum,slice,good]
  change (Fintype.card k:ℂ)⁻¹^2 * (∑ b : k,∑ r : k,phaseSum ψ
    {x | appendMask S h x ∧ b*r*(b+r)≠0 ∧ back (m:=m) (n:=2) (x+(r/(b+r)) • h)=0}
    (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)) = _
  simp_rw [orig]
  have changeVars := quadricZeroCentre_scalarChangeOn (fun _ : k ↦ True) slice
  simp only [and_true] at changeVars
  rw [changeVars]
  let reg := M (back (m:=m) (n:=2) h)
  have inner (u : k) (nu : u≠0) : (∑ ρ ∈ quadricZeroCentreRatios k, slice (u/ρ) (u/(1-ρ)))=
      if reg then (Fintype.card k:ℂ)^m*scaleTerm ψ F h w u else 0 := by
    have sliceEq (ρ : k) (hr : ρ∈quadricZeroCentreRatios k) :=
      zeroSlice ψ nt hom P model M radial h w nu (mem_filter.mp hr).2.1 (mem_filter.mp hr).2.2
    rw [Finset.sum_congr rfl sliceEq]
    by_cases keep : reg
    swap
    · simp [reg] at keep; simp [reg,keep]
    have rat (A : k) : (∑ ρ ∈ quadricZeroCentreRatios k, ψ (A*ρ))=MovingEightZeroCentre.punctured ψ A 0 1 := by
      rw [quadricZeroCentreRatios,Finset.sum_filter]; rfl
    by_cases comp : front (m:=m) (n:=2) w+u • front (m:=m) (n:=2) (gradientAt F h)=0
    · simp only [reg] at keep
      simp only [reg,keep,comp,and_self,ite_true,scaleTerm,←Finset.mul_sum,rat]
    · simp [reg,keep,comp,scaleTerm]
  rw [Finset.sum_congr rfl (fun u hu ↦ inner u (mem_filter.mp hu).2)]
  by_cases good : reg
  · have nonzero : (Fintype.card k:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [reg] at good
    simp only [reg,good,ite_true,←Finset.mul_sum,←mul_assoc]
    rw [show (Fintype.card k:ℂ)^m=(Fintype.card k:ℂ)^(m-2)*(Fintype.card k:ℂ)^2 by
      rw [←pow_add,show m-2+2=m by omega]]
    field_simp
  · simp [reg] at good; simp [reg,good]

/-- Exact normalized transform. On a regular displacement the remaining
sum has no endpoint cuts other than the two punctures of the ratio line. -/
theorem zeroPiece_formula (size : 2≤m) [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (nt : ψ≠1)
    {F : Poly k (m+2)} (hom : F.IsHomogeneous 3) (P : Pencil k m)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (h w : Vec k (m+2)) :
    zeroPiece ψ F P h w=if regularMember P (back (m:=m) (n:=2) h) then
      (Fintype.card k:ℂ)^(m-2) * ∑ u ∈ univ.filter (·≠0),scaleTerm ψ F h w u else 0 := by
  exact zeroPieceOn_formula size ψ nt hom P model (regularMember P)
    (fun c nz t ↦ by simp [regularMember,Pencil.matrix_smul,nz]) h w

end DimensionGrowth.Pencil.ZeroCentre
