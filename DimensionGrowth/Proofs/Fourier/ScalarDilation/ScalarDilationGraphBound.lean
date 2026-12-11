/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationGraphFamily
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Boundedness of the full one-parameter scalar family, including scalar
zero and arbitrary locally regular original phase and unit functions. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.ScalarDilation
open BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {n : ℕ} (A : Phase k 0 n)
local notation "Ω" => Alg k
local notation "orig" => graph (A.domain 0) (A.value 0) (A.unit 0)
local notation "W" => joint (dilation A).domain
local notation "read" v:arg => fun y : Vec (Ω) (1+n) ↦ (v) (front y) (back y)

private def outputMap (K : Type) [Field K] (n : ℕ) (phase : Bool) :
    Fin ((1+n)+1) → Poly K ((n+2)+1) :=
  let last : Fin ((n+2)+1) := (0:Fin 1).natAdd (n+2)
  Fin.snoc (Fin.append (fun t : Fin 1 ↦ X (t.natAdd (n+2))) (fun j : Fin n ↦ X ((j.castAdd 2).castAdd 1)))
    (if phase then X last * X (((0:Fin 2).natAdd n).castAdd 1) else X (((1:Fin 2).natAdd n).castAdd 1))

private theorem outputMap_degree (K : Type) [Field K] (n : ℕ) (phase : Bool) (i) :
    (outputMap K n phase i).totalDegree ≤ 2 := by
  cases i using Fin.lastCases with
  | last =>
    cases phase <;> simp [outputMap]
    exact (totalDegree_mul ..).trans (by simp)
  | cast j =>
    simp only [outputMap,Fin.snoc_castSucc]
    cases j using Fin.addCases <;> simp

private theorem parametrizedGraph (phase : Bool) :
    parametrizedImage (orig) (outputMap (Ω) n phase) =
      functionGraph (W) (if phase then (read (dilation A).value) else (read (dilation A).unit)) := by
  let val (x : Vec (Ω) (n+2)) (t : Vec (Ω) 1) := if phase then t 0 * back x 0 else back (m:=n) x 1
  let fn := if phase then (read (dilation A).value) else (read (dilation A).unit)
  have rule (x : Vec (Ω) (n+2)) (t : Vec (Ω) 1) :
      (fun i ↦ eval (Fin.append x t) (outputMap (Ω) n phase i)) = Fin.snoc (Fin.append t (front x)) (val x t) := by
    funext i
    cases i using Fin.lastCases with
    | last => cases phase <;> simp [outputMap,val,back]
    | cast j =>
      simp only [outputMap,Fin.snoc_castSucc]
      cases j using Fin.addCases <;> simp [front]
  have param (t : Vec (Ω) 1) (z : Vec (Ω) n) : front (Fin.append t z) = t := funext fun j ↦ Fin.append_left _ _ j
  have source (t : Vec (Ω) 1) (z : Vec (Ω) n) : back (Fin.append t z) = z := funext fun j ↦ Fin.append_right _ _ j
  have stem (z : Vec (Ω) (1+n)) (s : Ω) : front (Fin.snoc z s : Vec (Ω) ((1+n)+1)) = z :=
    funext fun _ ↦ Fin.snoc_castSucc ..
  have value (x : Vec (Ω) (n+2)) (hx : x ∈ orig) (t : Vec (Ω) 1) :
      val x t = fn (Fin.append t (front x)) := by
    have h₀ : back (m:=n) x 0 = A.value 0 (front x) := congrFun hx.2 0
    have h₁ : back (m:=n) x 1 = A.unit 0 (front x) := congrFun hx.2 1
    cases phase <;> simp [val,fn,dilation,source,param,h₀,h₁]
  ext y
  constructor
  · rintro ⟨x,hx,t,rfl⟩
    rw [rule]
    let y : Vec (Ω) ((1+n)+1) := Fin.snoc (Fin.append t (front x)) (val x t)
    have head : front (n:=1) y = Fin.append t (front x) := stem _ _
    change back (m:=1) (front (n:=1) y) ∈ A.domain 0 ∧ y (Fin.last (1+n)) = fn (front (n:=1) y)
    rw [head,source,show y (Fin.last (1+n)) = val x t from Fin.snoc_last ..]
    exact ⟨hx.1,value x hx t⟩
  · rintro ⟨member,endpt⟩
    let x := sectionPoint (A.value 0) (A.unit 0) (back (m:=1) (front (n:=1) y))
    have hx : x ∈ orig := section_mem _ _ _ _ member
    let t := front (m:=1) (n:=n) (front (n:=1) y)
    have xy : Fin.append t (front x) = front (n:=1) y := by
      rw [show front x = back (m:=1) (front (n:=1) y) from front_section ..]
      exact Fin.append_castAdd_natAdd
    refine ⟨x,hx,t,?_⟩
    rw [rule,value x hx,xy,← show y (Fin.last (1+n)) = fn (front (n:=1) y) from endpt]
    exact Fin.snoc_init_self y

/-- Before choosing the finite field, a single bound depending only on
the input budget bounds the joint domain, both function graphs, and the
regularity and Kummer-unit requirements of scalar dilation. -/
theorem dilation_bounded (b : ℕ) : ∃ D, ∀ (k : Type) [Field k] (n : ℕ) (A : Phase k 0 n),
    A.bounded b → (dilation A).bounded D := by
  let original (n : ℕ) := let c := n+2+b; c+c+c*c
  choose L bounds using fun n ↦ parametrizedImage_complexity (n+2) 1 ((1+n)+1) (original n) 2
  choose M project using fun n ↦ constructibleCoordinateImage_bound ((1+n)+1) (1+n) (L n) (Fin.castAdd 1)
  let D := (Finset.range (b+1)).sup (fun n ↦ max (L n) (M n))
  refine ⟨D,?_⟩
  intro k _ n A size
  have nb : n ≤ b := by have := size.1.1; omega
  have lim := Finset.le_sup (f:=fun n ↦ max (L n) (M n)) (Finset.mem_range.mpr (Nat.lt_succ_of_le nb))
  have g (phase : Bool) := bounds n (Alg k) _ (outputMap (Alg k) n phase) (complexity_nullary A size) (outputMap_degree _ _ _)
  have gc := g true
  have gu := g false
  rw [parametrizedGraph] at gc gu
  change complexity (functionGraph (joint (dilation A).domain) (fun y : Vec (Alg k) (1+n) ↦ (dilation A).value (front y) (back y))) (L n) at gc
  change complexity (functionGraph (joint (dilation A).domain) (fun y : Vec (Alg k) (1+n) ↦ (dilation A).unit (front y) (back y))) (L n) at gu
  let f := (fun y : Vec (Alg k) (1+n) ↦ (dilation A).value (front y) (back y))
  have pull (v : Vec (Alg k) (1+n)) (p : Poly (Alg k) n) : eval v (rename (Fin.natAdd 1) p) = eval (back v) p := eval_rename ..
  have image : (fun x : Vec (Alg k) ((1+n)+1) ↦ x ∘ Fin.castAdd 1) '' functionGraph (joint (dilation A).domain) f =
      joint (dilation A).domain := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx.1
    · intro hy
      let z : Vec (Alg k) ((1+n)+1) := Fin.snoc y (f y)
      have eq : front (n:=1) z = y := by funext j; exact Fin.snoc_castSucc (α := fun _ : Fin ((1+n)+1) ↦ (Alg k)) (f y) y j
      refine ⟨z,?_,eq⟩
      change front (n:=1) z ∈ joint (dilation A).domain ∧ z (Fin.last (1+n)) = f (front z)
      rw [eq]
      exact ⟨hy,Fin.snoc_last ..⟩
  have domain := project n (Alg k) _ gc
  rw [image] at domain
  refine ⟨domain.enlarge ((le_max_right ..).trans lim),gc.enlarge ((le_max_left ..).trans lim),
    gu.enlarge ((le_max_left ..).trans lim),?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,b₀,nz,eq⟩ := section_regular_of_bounded A size ((0:Fin 2).natAdd n) (back x) hx
    refine ⟨X ((0:Fin 1).castAdd n) * rename (Fin.natAdd 1) a,rename (Fin.natAdd 1) b₀,by simpa only [pull] using nz,?_⟩
    intro y hy den
    have h := eq (back y) hy (by simpa only [pull] using den)
    change front y 0 * A.value 0 (back y) * _ = _
    rw [map_mul,eval_X,pull,pull,mul_assoc]
    exact congrArg (fun c ↦ front y 0 * c) (by simpa [sectionPoint,Fin.append_right] using h)
  · intro x hx
    obtain ⟨a,b₀,nz,eq⟩ := section_regular_of_bounded A size ((1:Fin 2).natAdd n) (back x) hx
    refine ⟨rename (Fin.natAdd 1) a,rename (Fin.natAdd 1) b₀,by simpa only [pull] using nz,?_⟩
    intro y hy den
    change A.unit 0 (back y) * _ = _
    simpa only [sectionPoint,Fin.append_right,Matrix.cons_val_one,Matrix.cons_val_zero,pull]
      using eq (back y) hy (by simpa only [pull] using den)
  · intro x hx
    let y := Fin.append (0 : Vec (Alg k) 0) (back (m:=1) x)
    have f : front (n:=n) y = 0 := Subsingleton.elim ..
    have g : back (m:=0) y = back (m:=1) x := funext fun j ↦ Fin.append_right _ _ j
    have hy : y ∈ joint A.domain := by change back y ∈ A.domain (front y); rw [f,g]; exact hx
    have nonzero : A.unit (front y) (back y) ≠ 0 := size.2.2.2.2.2 y hy
    change A.unit 0 (back x) ≠ 0
    simpa only [f,g] using nonzero

end DimensionGrowth.ScalarDilation
