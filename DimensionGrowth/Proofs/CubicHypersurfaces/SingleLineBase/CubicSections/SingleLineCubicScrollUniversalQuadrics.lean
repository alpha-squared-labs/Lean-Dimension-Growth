/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollAllEndpoints
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm

/-! Polynomial coordinates for geometric quadratic systems at both endpoints.
All four matrices can vary over the algebraic closure. Specializing the
matrices recovers the original ordered output quadrics. -/
@[expose] public noncomputable section
open MvPolynomial Matrix Module
open scoped Classical
namespace DimensionGrowth.SingleLineCubicScroll.Universal

def entryIndex (i j l : Fin 4) : Fin 64 := finProdFinEquiv (i,finProdFinEquiv (j,l))

def quadraticRead {R : Type*} [CommRing R] (c : Vec R 64) (x : Vec R 4) : Vec R 4 :=
  fun i ↦ ∑ j,x j * ∑ l,c (entryIndex i j l)*x l

theorem quadraticParameters {k : Type} [Field k] [NeZero (2:k)] (M : NormalForms k 4 4) :
    ∃ c : Vec k 64,∀ x,quadraticRead c x=M.mapValue x := by
  choose A _sing _grad diag using fun i ↦ quadric_gradient (M.quadratic i)
  let e : Fin 4 × Fin 16 ≃ Fin 64 := finProdFinEquiv
  let f : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv
  let c : Vec k 64 := fun d ↦ (2:k)⁻¹*A (e.symm d).1 (f.symm (e.symm d).2).1 (f.symm (e.symm d).2).2
  refine ⟨c,fun x ↦ funext fun i ↦ ?_⟩
  have read (j l : Fin 4) : c (entryIndex i j l)=(2:k)⁻¹*A i j l := by simp [c,e,f,entryIndex]
  have eq : quadraticRead c x i=(2:k)⁻¹*quad (A i) x := by
    simp only [quadraticRead,read,quad,dot,mulVec,dotProduct]
    simp_rw [mul_assoc,←Finset.mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _;ring
  rw [eq,diag,←mul_assoc,inv_mul_cancel₀ (NeZero.ne _),one_mul];rfl

/-- The coefficients, mask frame, displacement and output frequency all
vary in the base of the same ground-field polynomial family. -/
abbrev coeffCount := 64+32
abbrev baseCount := coeffCount+8

private def coeff {R : Type*} (z : Vec R baseCount) : Vec R 64 := front (n:=32) (front (n:=8) z)
private def frame {R : Type*} (z : Vec R baseCount) : Vec R 32 := back (m:=64) (front (n:=8) z)
private def disp {R : Type*} (z : Vec R baseCount) : Vec R 4 := front (n:=4) (back (m:=coeffCount) z)
private def freq {R : Type*} (z : Vec R baseCount) : Vec R 4 := back (m:=4) (back (m:=coeffCount) z)

private def norm {R : Type*} [CommRing R] (shift : Bool) (z : Vec R baseCount) (q : Vec R 6) : Vec R 4 :=
  front (m:=4) (n:=2) q+if shift then disp z else 0

private def value {R : Type*} [CommRing R] (shift : Bool) (z : Vec R baseCount) (q : Vec R 6) :=
  quadraticRead (coeff z) (norm shift z q)

private def maskRead {R : Type*} [CommRing R] (shift : Bool) (z : Vec R baseCount) (q : Vec R 6) : Vec R 8 :=
  fun i ↦ ∑ j,frame z (finProdFinEquiv (i,j))*norm shift z q j

private def frequency {R : Type*} [CommRing R] (z : Vec R baseCount) (q : Vec R 6) : Vec R 8 :=
  Fin.append (back (m:=4) (n:=2) q 1 • value true z q) (front (m:=4) (n:=2) q)

private def relation {R : Type*} [CommRing R] (z : Vec R baseCount) (q : Vec R 6) : Vec R 4 :=
  back (m:=4) (n:=2) q 0 • value false z q+back (m:=4) (n:=2) q 1 • value true z q+freq z

private def scalars {R : Type*} [CommRing R] (q : Vec R 6) : R :=
  back (m:=4) (n:=2) q 0*back (m:=4) (n:=2) q 1*(back (m:=4) (n:=2) q 0+back (m:=4) (n:=2) q 1)

private abbrev arity := baseCount+6
private def symbolicBase : Vec (Poly ℤ arity) baseCount := fun i ↦ X (i.castAdd 6)
private def symbolicPoint : Vec (Poly ℤ arity) 6 := fun i ↦ X (i.natAdd baseCount)

private theorem natural {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (z : Vec R baseCount) (q : Vec R 6) :
    (∀ shift i,g (value shift z q i)=value shift (g ∘ z) (g ∘ q) i) ∧
    (∀ shift i,g (maskRead shift z q i)=maskRead shift (g ∘ z) (g ∘ q) i) ∧
    (∀ i,g (frequency z q i)=frequency (g ∘ z) (g ∘ q) i) ∧
    (∀ i,g (relation z q i)=relation (g ∘ z) (g ∘ q) i) ∧ g (scalars q)=scalars (g ∘ q) := by
  have nv (s : Bool) (i : Fin 4) : g (norm s z q i)=norm s (g ∘ z) (g ∘ q) i := by
    cases s <;> simp [norm,disp,front,back]
  have hv (s : Bool) (i) : g (value s z q i)=value s (g ∘ z) (g ∘ q) i := by
    simp [value,quadraticRead,map_sum,map_mul,nv,coeff,front]
  refine ⟨hv,fun s i ↦ ?_,fun i ↦ ?_,fun i ↦ ?_,?_⟩
  · simp [maskRead,map_sum,map_mul,nv,frame,back,front]
  · change Fin (4+4) at i
    cases i using Fin.addCases with
    | left i => simp [frequency,Pi.smul_apply,hv,back]
    | right i => simp only [frequency,Fin.append_right];rfl
  · simp [relation,Pi.smul_apply,hv,back,freq]
  · simp [scalars,back]

private theorem specialize {k : Type} [Field k] (z : Vec k baseCount) (q : Vec k 6) :
    let read := eval (Fin.append z q) ∘ map (Int.castRingHom k)
    (∀ s i,read (value s symbolicBase symbolicPoint i)=value s z q i) ∧
    (∀ s i,read (maskRead s symbolicBase symbolicPoint i)=maskRead s z q i) ∧
    (∀ i,read (frequency symbolicBase symbolicPoint i)=frequency z q i) ∧
    (∀ i,read (relation symbolicBase symbolicPoint i)=relation z q i) ∧
      read (scalars symbolicPoint)=scalars q := by
  let g := (eval (Fin.append z q)).comp (map (Int.castRingHom k))
  have h : g ∘ symbolicBase=z := by funext i;simp [g,symbolicBase]
  have t : g ∘ symbolicPoint=q := by funext i;simp [g,symbolicPoint]
  have eq := natural g symbolicBase symbolicPoint
  rw [h,t] at eq
  exact eq

end DimensionGrowth.SingleLineCubicScroll.Universal
