/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseNonzeroTrace
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists

/-! Polynomials for the inverse-centre chart and its completed phase,
in base, summation and twist coordinates over the original field. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneBaseNonzero
variable {k : Type} [Field k] {m d : ℕ}

abbrev Base (m d : ℕ) := ((m+1)+(m+1))+(d+d)
abbrev Fibre (m : ℕ) := ((m+1)+2)+1

structure Values (R : Type) (m : ℕ) where
  equation : Vec R (m+1)
  inverse : R
  openMask : R
  phase : R
  outputs : Vec R ((m+1)+(m+1))

def Values.map {R S : Type} (g : R → S) (V : Values R m) : Values S m :=
  ⟨g ∘ V.equation,g V.inverse,g V.openMask,g V.phase,g ∘ V.outputs⟩

def values {R : Type} [CommRing R] (ι : k →+* R) (G : Mat k d) (P : Poly k (m+1))
    (z : Vec R (Base m d)) (u : Vec R (Fibre m)) : Values R m :=
  let p : Vec R (m+1) := front (front (n:=d+d) z)
  let v : Vec R (m+1) := back (front (n:=d+d) z)
  let h : Vec R d := front (back (m:=(m+1)+(m+1)) z)
  let l : Vec R d := back (back (m:=(m+1)+(m+1)) z)
  let x : Vec R (m+1) := front (n:=2) (front (m:=(m+1)+2) (n:=1) u)
  let sr : Vec R 2 := back (m:=m+1) (front (m:=(m+1)+2) (n:=1) u)
  let j := back (m:=(m+1)+2) u 0
  let b := sr 0
  let r := sr 1
  let y := x 0
  let y' := (x+p) 0
  let coefficient := b*y+r*y'
  let gh (i : Fin d) := ∑ j, ι (G i j)*h j
  let half := ι (2:k)⁻¹
  let f (i : Fin d) := half*(l i+r*y'*gh i)
  let correction := ∑ i,f i*(∑ j,ι (G⁻¹ i j)*f j)
  { equation := fun i ↦ b*(y*x i)+r*(y'*(x+p) i)+v i
    inverse := j*coefficient-1
    openMask := b*r*(b+r)*y*y'
    phase := b*eval₂Hom ι x P+r*eval₂Hom ι (x+p) P +r*y'*half*(∑ i,h i*gh i) - (2:R)*j*correction
    outputs := Fin.append (fun i ↦ r*(y'*(x+p) i)) x }

theorem values_map {R S : Type} [CommRing R] [CommRing S] (ι : k →+* R) (g : R →+* S)
    (G : Mat k d) (P : Poly k (m+1)) (z : Vec R (Base m d)) (u : Vec R (Fibre m)) :
    (values ι G P z u).map g=values (g.comp ι) G P (g ∘ z) (g ∘ u) := by
  refine Values.mk.injEq .. |>.mpr ⟨funext (fun i ↦ ?_),?_,?_,?_,funext (fun i ↦ ?_)⟩
  all_goals dsimp only [Values.map,values,Function.comp_apply]
  all_goals try cases i using Fin.addCases (m:=m+1) (n:=m+1)
  all_goals simp only [Fin.append_left,Fin.append_right,map_add,map_sub,map_mul,map_sum,map_ofNat,map_one,
    MvPolynomial.map_eval₂Hom,RingHom.comp_apply,Pi.add_apply]
  all_goals rfl

def polynomials (G : Mat k d) (P : Poly k (m+1)) : Values (Poly k (Base m d+Fibre m)) m :=
  values C G P (front (m:=Base m d) (n:=Fibre m) X) (back (m:=Base m d) (n:=Fibre m) X)

theorem polynomials_eval {R : Type} [CommRing R] (ι : k →+* R) (G : Mat k d) (P : Poly k (m+1))
    (z : Vec R (Base m d)) (u : Vec R (Fibre m)) :
    (polynomials G P).map (eval₂Hom ι (Fin.append z u))=values ι G P z u := by
  rw [polynomials,values_map]
  have coef : (eval₂Hom ι (Fin.append z u)).comp (C : k →+* Poly k (Base m d+Fibre m))=ι := RingHom.ext fun i ↦ by simp
  have head : eval₂Hom ι (Fin.append z u) ∘ (front (m:=Base m d) (n:=Fibre m) (X : Vec (Poly k _) _))=z := by
    funext i;simp [front]
  have tailEq : eval₂Hom ι (Fin.append z u) ∘ (back (m:=Base m d) (n:=Fibre m) (X : Vec (Poly k _) _))=u := by
    funext i;simp [back,-Fin.natAdd_eq_addNat]
  rw [coef,head,tailEq]

def twists (G : Mat k d) (P : Poly k (m+1)) : Twists k (Base m d) (Fibre m) ((m+1)+(m+1)) where
  domain z := {u | let V := values (algebraMap k (Alg k)) G P z u
    V.equation=0 ∧ V.inverse=0 ∧ V.openMask≠0}
  phase := (polynomials G P).phase
  outputs := (polynomials G P).outputs

end DimensionGrowth.PlaneBaseNonzero
