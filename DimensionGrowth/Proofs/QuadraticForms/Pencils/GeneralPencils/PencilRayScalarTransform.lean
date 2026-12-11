/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFixedScale
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreScalarChange
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums

/-! The nonopposite part of the original normalized scalar transform at
centres on one punctured normal ray. The two changes of variables do not
change the determinant masks or the original frequency. -/

@[expose] public noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

private theorem raySum (q : Vec k 2) (nq : q≠0) (g : Vec k 2 → ℂ) :
    (∑ v : Vec k 2, if ∃ t : k,t≠0 ∧ t • q=v then g v else 0) =
      ∑ t : k, if t≠0 then g (t • q) else 0 := by
  let D := univ.filter (·≠(0:k))
  have eq : univ.filter (fun v : Vec k 2 ↦ ∃ t : k,t≠0 ∧ t • q=v)=D.image (· • q) := by ext; simp [D]
  rw [←sum_filter,eq,sum_image (smul_left_injective k nq).injOn,sum_filter]

private theorem raySlice [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3)
    (P : Pencil k m) (q : Vec k 2) (nq : q≠0) (h w : Vec k (m+2)) {u r : k} (nu : u≠0) (nr : r≠0) (no : r≠1) :
    let a := u/r
    let b := u/(1-r)
    let S := {x | ZeroCentre.regularMember P (back (m:=m) (n:=2) x)}
    let f := w+u • gradientAt F h
    let p := back (m:=m) (n:=2) h
    phaseSum ψ {x | appendMask S h x ∧ ∃ t : k,t≠0 ∧ t • q=back (m:=m) (n:=2) (x+(b/(a+b)) • h)}
      (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x) =
      ∑ t : k, if t≠0 ∧ rayEndpointPair P p r (t • q) then
        ψ (u*(1-2*r)*eval h F-r*dot w h)*rayTangentSum ψ F q (u/(r*(1-r))) t (front (n:=2) f) (back (m:=m) f) else 0 := by
  intro a b S f p
  let σ := u/(r*(1-r))
  let off := u*(1-2*r)*eval h F-r*dot w h
  obtain ⟨_,_,ratio⟩ := quadricZeroCentre_scalar_inverse u r nu nr no
  change b/(a+b)=r at ratio
  have den : 1-r≠0 := sub_ne_zero.mpr no.symm
  have sa : (1-r)*σ=a := by dsimp [σ,a]; field_simp
  have sb : r*σ=b := by dsimp [σ,b]; field_simp
  have scale : σ*r*(1-r)=u := by dsimp [σ]; field_simp
  let part (v : Vec k 2) := ∃ t : k,t≠0 ∧ t • q=v
  let term (v : Vec k 2) := if rayEndpointPair P p r v then
    ψ off*∑ x : Vec k m,ψ (σ*eval (Fin.append x v) F+dot (front (n:=2) f) x+dot (back (m:=m) f) v) else 0
  calc
    _ = ∑ v : Vec k 2,if part v then term v else 0 := by
      unfold phaseSum
      rw [←(Equiv.subRight (r • h)).sum_comp,←(Fin.appendEquiv (α:=k) m 2).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
      apply sum_congr rfl; intro v _
      have value (x : Vec k m) : let z := Fin.append x v
          a*eval (z-r • h) F+b*eval (z+(1-r) • h) F+dot w (z-r • h) =
          σ*eval z F+dot (front (n:=2) f) x+dot (back (m:=m) f) v+off := by
        intro z
        rw [←sa,←sb,cubicRegularPair_centre hom,scale,dot_append (s:=m) (b:=2)]
        dsimp only [f,off,z]; ring
      have tail (x : Vec k m) : back (m:=m) (Fin.append x v)=v := funext fun i ↦ Fin.append_right _ _ i
      have plus (z : Vec k (m+2)) : z-r • h+h=z+(1-r) • h := by rw [sub_smul,one_smul]; abel
      have test (x : Vec k m) : appendMask S h (Fin.append x v-r • h) ↔ rayEndpointPair P p r v := by
        unfold appendMask
        rw [plus]
        change ZeroCentre.regularMember P (back (m:=m) (Fin.append x v)-r • p) ∧
          ZeroCentre.regularMember P (back (m:=m) (Fin.append x v)+(1-r) • p) ↔ _
        rw [tail]; rfl
      have app (x : Vec k m) : (Fin.appendEquiv (α:=k) m 2) (x,v)=Fin.append x v := rfl
      simp only [app,Equiv.subRight_apply,Set.mem_ofPred_eq,ratio,sub_add_cancel,tail,test,plus,value,AddChar.map_add_eq_mul]
      by_cases on : part v
      · by_cases both : rayEndpointPair P p r v
        · simp only [term,on,both,part,ite_true,true_and,mul_sum] at *
          apply sum_congr rfl
          intro x _
          simp only [AddChar.map_add_eq_mul]
          ring
        · simp [both,on,term]
      · have absent : ¬ ∃ t : k, t≠0 ∧ t • q=v := on
        simp [part,absent]
    _ = _ := by
      rw [show (∑ v : Vec k 2,if part v then term v else 0)=_ from raySum q nq term]
      apply sum_congr rfl; intro t _
      by_cases nz : t≠0 <;> by_cases keep : rayEndpointPair P p r (t • q) <;>
        simp [term,nz,keep,rayTangentSum,σ,off]

/-- Exact barycentre and scalar reindexing for the contribution of one punctured ray. -/
theorem rayPiece_eq_fixed [NeZero (2:k)] [NeZero (3:k)] (ψ : AddChar k ℂ) (F : Poly k (m+2)) (hom : F.IsHomogeneous 3)
    (P : Pencil k m) (q : Vec k 2) (nq : q≠0) (h w : Vec k (m+2)) :
    rayPiece ψ F P q h w=(Fintype.card k:ℂ)⁻¹^2 * ∑ u : k,if u=0 then 0 else fixedRaySum ψ F P q h w u := by
  let S := {x | ZeroCentre.regularMember P (back (m:=m) (n:=2) x)}
  let slice (a b : k) := phaseSum ψ {x | appendMask S h x ∧ ∃ t : k,t≠0 ∧ t • q=back (m:=m) (n:=2) (x+(b/(a+b)) • h)}
    (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)
  have orig (a b : k) : phaseSum ψ {x | appendMask S h x ∧ a*b*(a+b)≠0 ∧ ∃ t : k,t≠0 ∧ t • q=back (m:=m) (n:=2) (x+(b/(a+b)) • h)}
      (fun x ↦ a*eval x F+b*eval (x+h) F+dot w x)=if a*b*(a+b)≠0 then slice a b else 0 := by
    by_cases good : a*b*(a+b)≠0 <;> simp [phaseSum,slice,good]
  unfold rayPiece scalarPiece
  apply congrArg (_*·)
  trans ∑ a : k, ∑ b : k, if a*b*(a+b)≠0 then slice a b else 0
  · exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ orig a b
  have changeVars := quadricZeroCentre_scalarChangeOn (fun _ : k ↦ True) slice
  simp only [and_true] at changeVars
  rw [changeVars,sum_filter]
  apply sum_congr rfl; intro u _
  by_cases nu : u=0
  · simp [nu]
  rw [ite_eq_left nu,ite_eq_right nu,quadricZeroCentreRatios,sum_filter,fixedRaySum]
  apply sum_congr rfl; intro r _
  by_cases rat : r≠0 ∧ r≠1
  · rw [ite_eq_left rat]
    have condition (T : Prop) : (r≠0 ∧ r≠1 ∧ T) ↔ T :=
      ⟨fun e ↦ e.2.2, fun e ↦ ⟨rat.1,rat.2,e⟩⟩
    simp_rw [condition]
    exact raySlice ψ F hom P q nq h w nu rat.1 rat.2
  · simp only [ite_eq_right rat]; symm
    apply sum_eq_zero; intro t _
    exact ite_eq_right (fun hit ↦ rat ⟨hit.1,hit.2.1⟩)

end DimensionGrowth.Pencil
