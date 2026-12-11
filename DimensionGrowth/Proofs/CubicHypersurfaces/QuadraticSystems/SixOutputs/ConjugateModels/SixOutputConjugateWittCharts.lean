/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.ConjugateModels.SixOutputConjugateWittCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseHessianRank
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarKernelPairs
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Finite inverse images for the two rational charts that match a binary
quadratic value to the hyperbolic plane. The first sixteen coordinates
are left free and the last four are the binary displacement and covector. -/
@[expose] public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixOutputConjugate

def binaryInput {R : Type} (flip : Bool) (t y : R) : Vec R 2 :=
  if flip then ![y,t] else ![t,y]

/-- On the inverse chart, y is the unknown original coordinate and j is
forced to be the inverse of the first hyperbolic coordinate. -/
def tests {R : Type} [CommRing R] (A : Mat R 2) (flip : Bool) (z : Vec R 20) (v : Vec R 2) : Vec R 2 :=
  let t := back (m:=16) (n:=4) z 0
  let t' := back (m:=16) (n:=4) z 1
  let h := binaryInput flip t (v 0)
  ![h ⬝ᵥ (A *ᵥ h)-2*t*t',t*v 1-1]

def recover {R : Type} [CommRing R] (A : Mat R 2) (flip : Bool) (z : Vec R 20) (v : Vec R 2) : Vec R 20 :=
  let h := binaryInput flip (back (m:=16) (n:=4) z 0) (v 0)
  packed (front (m:=16) (n:=4) z) h ((back (m:=16) (n:=4) z 3*v 1) • (A *ᵥ h))

private theorem map_tests {R E : Type} [CommRing R] [CommRing E] (φ : R →+* E) (A : Mat R 2)
    (flip : Bool) (z : Vec R 20) (v : Vec R 2) :
    φ ∘ tests A flip z v=tests (A.map φ) flip (φ ∘ z) (φ ∘ v) := by
  cases flip <;> funext i <;> fin_cases i <;> simp [tests,binaryInput,dotProduct,mulVec,Fin.sum_univ_two,back,map_ofNat]

private theorem map_recover {R E : Type} [CommRing R] [CommRing E] (φ : R →+* E) (A : Mat R 2)
    (flip : Bool) (z : Vec R 20) (v : Vec R 2) :
    φ ∘ recover A flip z v=recover (A.map φ) flip (φ ∘ z) (φ ∘ v) := by
  funext i
  change Fin (16+(2+2)) at i
  cases i using Fin.addCases with
  | left i => simp [recover,packed,front,Function.comp_def]
  | right i => cases i using Fin.addCases with
    | left i => simp only [Function.comp_apply,recover,packed,Fin.append_left,Fin.append_right];cases flip <;> fin_cases i <;> rfl
    | right i => simp only [Function.comp_apply,recover,packed,Fin.append_right];cases flip <;> fin_cases i <;> simp [binaryInput,back,mulVec,dotProduct,Fin.sum_univ_two]

variable {k : Type} [Field k]

def chartSource (A : Mat k 2) (flip : Bool) (S : Set (Vec k 20)) : Set (Vec k (20+2)) :=
  {z | front (m:=20) (n:=2) z∈S ∧ tests A flip (front (m:=20) (n:=2) z) (back (m:=20) (n:=2) z)=0}

def chartImage (A : Mat k 2) (flip : Bool) (S : Set (Vec k 20)) : Set (Vec k 20) :=
  (fun z ↦ recover A flip (front (m:=20) (n:=2) z) (back (m:=20) (n:=2) z)) '' chartSource A flip S

private theorem chartFibre_finite (A : Mat k 2) (flip : Bool) (a : (if flip then A 0 0 else A 1 1)≠0)
    (z : Vec k 20) : {v : Vec k 2 | tests A flip z v=0}.Finite := by
  let t := back (m:=16) (n:=4) z 0
  let w := back (m:=16) (n:=4) z 1
  let A₂ := if flip then A 0 0 else A 1 1
  let A₀ := if flip then A 1 1 else A 0 0
  let G : Polynomial k := Polynomial.C A₂*Polynomial.X^2+Polynomial.C ((A 1 0+A 0 1)*t)*Polynomial.X+
    Polynomial.C (A₀*t^2-2*t*w)
  have ng : G≠0 := by
    intro zero
    have eq := congrArg (fun q : Polynomial k ↦ q.coeff 2) zero
    apply a
    simpa only [G,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_X,Polynomial.coeff_C,
      Polynomial.coeff_zero,ite_true,show (1:ℕ)≠2 by decide,show (2:ℕ)≠1 by decide,show (2:ℕ)≠0 by decide,ite_false,mul_one,mul_zero,add_zero] using eq
  let f (y : k) : Vec k 2 := ![y,t⁻¹]
  apply (G.roots.toFinset.finite_toSet.image f).subset
  intro v hz
  have first := congrFun hz 0
  have last := congrFun hz 1
  have inverse : t*v 1=1 := sub_eq_zero.mp last
  have nt := left_ne_zero_of_mul (inverse ▸ one_ne_zero)
  have src : G.eval (v 0)=0 := by
    cases flip <;> simp [G,A₂,A₀] <;>
      simp [tests,binaryInput,mulVec,dotProduct,Fin.sum_univ_two,t,w] at first ⊢ <;> linear_combination first
  refine ⟨v 0,Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ng).mpr src),?_⟩
  have iv : v 1=t⁻¹ := by apply mul_left_cancel₀ nt;rw [inverse,mul_inv_cancel₀ nt]
  funext i;fin_cases i
  · rfl
  · exact iv.symm

private theorem mapped_degree_cap {ι R : Type} [Fintype ι] [CommRing R] {n : ℕ}
    (φ : R →+* k) (P : ι → Poly R n) (i : ι) : (map φ (P i)).totalDegree≤Finset.univ.sup (fun j ↦ (P j).totalDegree) :=
  (show (map φ (P i)).totalDegree≤(P i).totalDegree from Finset.sup_mono (support_map_subset φ (P i))).trans
    (Finset.le_sup (f:=fun j ↦ (P j).totalDegree) (Finset.mem_univ i))

set_option maxHeartbeats 600000 in
/-- The inverse chart of every bounded constructible support has bounded
complexity and preserves its dimension bound. Only the leading coefficient
of the missing square needs to be nonzero over the algebraic closure. -/
theorem chartImage_bounds (b : ℕ) : ∃ B,∀ (k : Type) [Field k] [IsAlgClosed k] (A : Mat k 2) (flip : Bool)
    (S : Set (Vec k 20)), (if flip then A 0 0 else A 1 1)≠0 → complexity S b →
      complexity (chartImage A flip S) B ∧ ∀ d : ℕ,dimAtMost S d → dimAtMost (chartImage A flip S) d := by
  let R := Poly ℤ 4
  let U : Mat R 2 := !![X 0,X 1;X 2,X 3]
  let D : Mat (Poly R (20+2)) 2 := U.map C
  let V : Vec (Poly R (20+2)) (20+2) := X
  let H (f : Bool) := tests D f (front V) (back V)
  let J (f : Bool) := recover D f (front V) (back V)
  let hdeg := max 2 (Finset.univ.sup (fun i : Bool × Fin 2 ↦ (H i.1 i.2).totalDegree))
  let jdeg := Finset.univ.sup (fun i : Bool × Fin 20 ↦ (J i.1 i.2).totalDegree)
  let c := 22+hdeg+1
  let b' := (22+b)+c+(22+b)*c
  obtain ⟨B,images⟩ := parametrizedImage_complexity 22 0 20 b' jdeg
  refine ⟨B,?_⟩
  intro k _ _ A f S na cx
  let φ : R →+* k := eval₂Hom (Int.castRingHom k) ![A 0 0,A 0 1,A 1 0,A 1 1]
  have coeff (i : Fin 4) : φ (X i)=(![A 0 0,A 0 1,A 1 0,A 1 1] : Vec k 4) i := eval₂_X ..
  have readA : U.map φ=A := by ext i j;fin_cases i <;> fin_cases j <;> simp [U,coeff]
  let F (i : Fin 2) := map φ (H f i)
  let G (i : Fin 20) := map φ (J f i)
  have matrixRead (x : Vec k 22) : D.map ((eval x).comp (map φ))=A := by ext i j;simpa [D] using congrFun (congrFun readA i) j
  have evalH (x : Vec k 22) : (fun i ↦ eval x (F i))=tests A f (front (m:=20) (n:=2) x) (back (m:=20) (n:=2) x) := by
    have eq := map_tests ((eval x).comp (map φ)) D f (front V) (back V)
    rw [matrixRead] at eq
    change (fun i ↦ eval x (F i))=tests A f (x ∘ Fin.castAdd 2) (x ∘ Fin.natAdd 20)
    simpa [F,H,V,Function.comp_def,front,back] using eq
  have evalJ (x : Vec k 22) : (fun i ↦ eval x (G i))=recover A f (front (m:=20) (n:=2) x) (back (m:=20) (n:=2) x) := by
    have eq := map_recover ((eval x).comp (map φ)) D f (front V) (back V)
    rw [matrixRead] at eq
    change (fun i ↦ eval x (G i))=recover A f (x ∘ Fin.castAdd 2) (x ∘ Fin.natAdd 20)
    simpa [G,J,V,Function.comp_def,front,back] using eq
  let Y := chartSource A f S
  let L : Chart k 22 := ⟨List.ofFn F,[]⟩
  have lc : L.bounded hdeg := by
    refine ⟨by simp [L,hdeg],?_⟩
    simp only [L,List.append_nil,List.forall_mem_ofFn_iff]
    intro i
    change (map φ (H f i)).totalDegree≤hdeg
    let P (j : Bool × Fin 2) := H j.1 j.2
    exact (mapped_degree_cap φ P (f,i)).trans (le_max_right 2 (Finset.univ.sup fun j ↦ (P j).totalDegree))
  have yc : complexity Y b' := by
    convert (cx.pullCoordinates (Fin.castAdd 2)).inter (Chart.complexity_carrier lc) using 1
    ext x
    change (front (m:=20) (n:=2) x∈S ∧ tests A f (front (m:=20) (n:=2) x) (back (m:=20) (n:=2) x)=0) ↔ (_ ∧ x∈L.carrier)
    rw [←evalH]
    simp [L,Chart.carrier,funext_iff,Function.comp_def]
    intros; rfl
  have eq : chartImage A f S=parametrizedImage (a:=0) Y G := by
    ext t
    constructor
    · rintro ⟨x,mem,eq⟩;refine ⟨x,mem,0,?_⟩
      rw [show Fin.append x (0 : Vec k 0)=x from funext (Fin.append_left x 0),evalJ];exact eq
    · rintro ⟨x,mem,o,rfl⟩;refine ⟨x,mem,?_⟩
      rw [show Fin.append x o=x from funext (Fin.append_left x o),evalJ]
  rw [eq]
  have dg (i : Fin 20) : (G i).totalDegree≤jdeg := mapped_degree_cap φ (fun j : Bool × Fin 20 ↦ J j.1 j.2) (f,i)
  refine ⟨images k Y G yc dg,?_⟩
  intro d ds
  have dy : dimAtMost Y d := by
    apply incidence_dimension_over_head (m:=20) (n:=2) (d:=0) Y yc S ds (fun _ h ↦ h.1)
    intro x
    apply dimAtMost_zero_of_finite ((chartFibre_finite A f na x).subset ?_)
    intro v hv
    have eq := hv.2
    change tests A f x v=0
    simpa only [show front (Fin.append x v)=x from funext (Fin.append_left x v),
      show back (Fin.append x v)=v from funext (Fin.append_right x v)] using eq
  exact dimAtMost_of_affineDim_le _ ((parametrizedImage_dimension (a:=0) Y G).trans (by simpa using affineDim_le_of_dimAtMost dy))

/-- A point matched to a hyperbolic displacement belongs to the pulled
support over every extension carrying the data. -/
theorem chartImage_mem (A : Mat k 2) (flip : Bool) (S : Set (Vec k 20)) (u : Vec k 16)
    (t v y s : k) (nt : t≠0) (value : quad A (binaryInput flip t y)=2*t*v)
    (mem : packed u ![t,v] ![s*v,s*t]∈S) :
    packed u (binaryInput flip t y) (s • (A *ᵥ binaryInput flip t y))∈chartImage A flip S := by
  let z := packed u ![t,v] ![s*v,s*t]
  let extra : Vec k 2 := ![y,t⁻¹]
  let x := Fin.append z extra
  have first : front (n:=2) x=z := funext (Fin.append_left z extra)
  have last : back (m:=20) x=extra := funext (Fin.append_right z extra)
  have head : front (n:=4) z=u := funext (Fin.append_left u _)
  have tail : back (m:=16) (n:=4) z=Fin.append (![t,v]:Vec k 2) (![s*v,s*t]:Vec k 2) := funext (Fin.append_right u _)
  have t₀ : back (m:=16) (n:=4) z 0=t := by rw [tail];rfl
  have t₁ : back (m:=16) (n:=4) z 1=v := by rw [tail];rfl
  have t₃ : back (m:=16) (n:=4) z 3=s*t := by rw [tail];rfl
  refine ⟨x,⟨first ▸ mem,?_⟩,?_⟩
  · rw [first,last];funext i;fin_cases i
    · change _ ⬝ᵥ (A *ᵥ _) - 2*_*_=0
      rw [t₀,t₁];exact sub_eq_zero.mpr value
    · change _*t⁻¹-1=0;rw [t₀,mul_inv_cancel₀ nt,sub_self]
  · change recover A flip (front x) (back x)=_
    rw [first,last];simp [recover,head,t₀,t₃,extra,nt]

end DimensionGrowth.SixOutputConjugate
