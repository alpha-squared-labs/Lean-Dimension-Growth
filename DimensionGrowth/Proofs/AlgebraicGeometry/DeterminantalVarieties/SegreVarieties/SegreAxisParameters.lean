/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreEndpointStrata
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeRationalCoordinate
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Polynomial parameters on the exceptional four-dimensional trilinear
fibre. They include its limiting points, so affine spans can be tested on
the entire parameter space for each top component individually. -/

@[expose] public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- An irreducible parameter image of dimension at most e which contains
the original set is contained in any of its e-dimensional top components. -/
theorem irreducibleParameters_subset_topComponent {n e : ℕ} (T S C : Set (Vec k n))
    (prime : (vanishingIdeal k T).IsPrime) (cap : affineDim T≤e)
    (cover : S⊆T) (top : topComponent S C e) : T⊆C := by
  let I := vanishingIdeal k T
  let J := vanishingIdeal k C
  have le : I≤J := fun f hf x hx ↦ top.2.2.2 hx f (vanishingIdeal_anti_mono cover hf)
  have eq : I=J := by
    by_contra h
    obtain ⟨f,hf,nf⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne le h)
    let _ : I.IsPrime := prime
    have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor le) (Ideal.Quotient.factor_surjective _)
      (mem_nonZeroDivisors_of_ne_zero (fun h ↦ nf (Ideal.Quotient.eq_zero_iff_mem.mp h)))
      (show Ideal.Quotient.factor le (Ideal.Quotient.mk I f)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hf)
    change affineDim C+1≤affineDim T at drop
    rw [top.2.2.1] at drop
    exact (by exact_mod_cast Nat.not_succ_le_self e : ¬(e:WithBot ℕ∞)+1≤e) (drop.trans cap)
  intro x hx
  rw [←top.1,←show I=vanishingIdeal k C from eq]
  exact zeroLocus_vanishingIdeal_le _ hx

/-- A polynomial image from affine e-space whose closure contains an
e-dimensional top component of a subset coincides densely with that
component. In particular even parameter values outside the original open
map into the component. -/
theorem polynomialParameters_mem_topComponent [Infinite k] {n e : ℕ}
    (P : Fin n → Poly k e) (S C : Set (Vec k n))
    (cover : S⊆Set.range (fun x i ↦ eval x (P i))) (top : topComponent S C e) :
    ∀ x : Vec k e,(fun i ↦ eval x (P i))∈C := by
  let T := (fun x i ↦ eval x (P i)) '' (Set.univ : Set (Vec k e))
  have range : Set.range (fun x i ↦ eval x (P i))=T := Set.image_univ.symm
  have prime : (vanishingIdeal k T).IsPrime := by
    have bot : vanishingIdeal k (Set.univ : Set (Vec k e))=⊥ := bot_unique fun _ hf ↦
      MvPolynomial.funext fun x ↦ (hf x (Set.mem_univ _)).trans (map_zero _).symm
    rw [show T=_ from rfl,polynomialImage_vanishingIdeal,bot]
    exact Ideal.isPrime_bot.comap _
  have cap : affineDim T≤e := by
    have sub : T⊆parametrizedImage (a:=0) (Set.univ : Set (Vec k e)) P := by
      rintro _ ⟨x,_,rfl⟩
      refine ⟨x,Set.mem_univ _,Fin.elim0,?_⟩
      rw [Fin.append_elim0]
      rfl
    exact (affineDim_mono sub).trans ((parametrizedImage_dimension _ _).trans_eq (by rw [affineDim_univ]; simp))
  exact fun x ↦ irreducibleParameters_subset_topComponent T S C prime cap (range ▸ cover) top
    (Set.mem_image_of_mem _ (Set.mem_univ x))

/-- Both orientations of the two binary factors in their original order. -/
def segreAxisBlocks (swap : Bool) (x y : Vec k 2) : Vec k 4 :=
  if swap then ![y 0,y 1,x 0,x 1] else ![x 0,x 1,y 0,y 1]

private theorem segreAxis_output_zero (swap : Bool) (x y : Vec k 2) :
    segreFourValues (segreAxisBlocks swap x y)=0 ↔ x=0 ∨ y=0 := by
  have binary (u : Vec k 2) : (u 0=0 ∧ u 1=0) ↔ u=0 :=
    ⟨fun h ↦ funext fun i ↦ by fin_cases i <;> first | exact h.1 | exact h.2,
      fun h ↦ ⟨congrFun h 0,congrFun h 1⟩⟩
  rw [segreFour_zero_iff]
  cases swap <;> simp [segreAxisBlocks,binary,or_comm]

def segreAxisParam (swap : Bool) (Y X : Vec k 2) (s ρ : k) : Vec k (4+2) :=
  Fin.append (segreAxisBlocks swap X ((-ρ) • Y)) ![s*(1-ρ),s*ρ]

/-- The original endpoint parameters are recovered without adjoining
roots. The first two variables are the surviving binary factor, and
the others are s=b+r and ρ=r/(b+r). -/
theorem segreAxis_endpoint_parameters (M : NormalForms k 4 4) (tensor : ∀ x,M.mapValue x=segreFourValues x)
    (swap : Bool) (Y : Vec k 2) {z : Vec k (4+2)} (hz : z∈twoEndpointFiber M (segreAxisBlocks swap 0 Y) 0) :
    ∃ X : Vec k 2,∃ s ρ : k,z=segreAxisParam swap Y X s ρ := by
  let t : Vec k 4 := front (n:=2) z
  let b := back (m:=4) z 0
  let r := back (m:=4) z 1
  let s := b+r
  have ns : s≠0 := right_ne_zero_of_mul hz.1
  let ρ := r/s
  have rEq : s*ρ=r := by dsimp only [ρ]; field_simp
  have bEq : s*(1-ρ)=b := by rw [mul_sub,mul_one,rEq]; dsimp [s]; ring
  obtain ⟨X,B,tForm⟩ : ∃ X B : Vec k 2,t=segreAxisBlocks swap X B := by
    cases swap
    · exact ⟨![t 0,t 1],![t 2,t 3],funext fun i ↦ by fin_cases i <;> rfl⟩
    · exact ⟨![t 2,t 3],![t 0,t 1],funext fun i ↦ by fin_cases i <;> rfl⟩
  have nx : X≠0 := fun n ↦ hz.2.1 ((tensor t).trans (tForm ▸ (segreAxis_output_zero swap X B).mpr (Or.inl n)))
  have shift : M.mapValue (segreAxisBlocks swap 0 Y)=0 := (tensor _).trans ((segreAxis_output_zero ..).mpr (Or.inl rfl))
  have cleared := twoEndpoint_clearedCentre M (segreAxisBlocks swap 0 Y) 0 hz
  change M.mapValue (s • t+r • segreAxisBlocks swap 0 Y) = -(s • (0:Vec k 4)+(b*r) • M.mapValue _) at cleared
  rw [tensor,shift,smul_zero,smul_zero,zero_add,neg_zero,tForm] at cleared
  have block : s • segreAxisBlocks swap X B+r • segreAxisBlocks swap 0 Y=segreAxisBlocks swap (s • X) (s • B+r • Y) := by
    cases swap <;> funext i <;> fin_cases i <;> simp [segreAxisBlocks]
  have last := ((segreAxis_output_zero ..).mp (block ▸ cleared)).resolve_left (smul_ne_zero ns nx)
  have formB : B=(-ρ) • Y := by
    funext i
    have h := congrFun last i
    change s*B i+r*Y i=0 at h
    change B i= -(r/s)*Y i
    field_simp [ns]
    linear_combination h
  refine ⟨X,s,ρ,?_⟩
  have tailEq : (back (m:=4) z : Vec k 2)=![s*(1-ρ),s*ρ] := by
    rw [bEq,rEq]
    funext i
    fin_cases i <;> rfl
  rw [←Fin.append_castAdd_natAdd (m:=4) (n:=2) (f:=z)]
  exact congrArg₂ Fin.append (tForm.trans (congrArg (segreAxisBlocks swap X) formB)) tailEq

private def axisPolynomial (swap : Bool) (Y : Vec k 2) : Fin (4+2) → Poly k 4 :=
  Fin.append (if swap then ![-X 3*C (Y 0),-X 3*C (Y 1),X 0,X 1]
    else ![X 0,X 1,-X 3*C (Y 0),-X 3*C (Y 1)]) ![X 2*(1-X 3),X 2*X 3]

private theorem axisPolynomial_value (swap : Bool) (Y X : Vec k 2) (s ρ : k) :
    (fun i ↦ eval ![X 0,X 1,s,ρ] (axisPolynomial swap Y i))=segreAxisParam swap Y X s ρ := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    simp only [axisPolynomial,segreAxisParam,Fin.append_left]
    cases swap <;> fin_cases i <;> simp [segreAxisBlocks]
  | right i =>
    simp only [axisPolynomial,segreAxisParam,Fin.append_right]
    fin_cases i <;> simp

/-- Each four-dimensional component in the original six-coordinate fibre
contains the entire polynomial parametrization, including the boundary
where one of the scalars vanishes. -/
theorem segreAxis_parameters_mem_component [Infinite k] (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) (swap : Bool) (Y : Vec k 2) (C : Set (Vec k (4+2)))
    (top : topComponent (twoEndpointFiber M (segreAxisBlocks swap 0 Y) 0) C 4) :
    ∀ X s ρ,segreAxisParam swap Y X s ρ∈C := by
  intro X s ρ
  rw [←axisPolynomial_value swap Y X s ρ]
  refine polynomialParameters_mem_topComponent (axisPolynomial swap Y) _ C ?_ top ![X 0,X 1,s,ρ]
  intro z hz
  obtain ⟨X,s,ρ,rfl⟩ := segreAxis_endpoint_parameters M tensor swap Y hz
  exact ⟨![X 0,X 1,s,ρ],axisPolynomial_value swap Y X s ρ⟩

end DimensionGrowth
