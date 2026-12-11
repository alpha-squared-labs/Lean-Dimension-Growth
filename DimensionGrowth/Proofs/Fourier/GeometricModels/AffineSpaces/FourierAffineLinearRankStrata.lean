/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierKernelRanks
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseBounds
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.GeometricTwistSupport

/-! Uniform constant-rank strata for affine-linear phases on full affine
fibres. Two fixed level values detect the nonconstant fibres using only
the complexity of the original phase graph. -/

public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier
variable {k : Type} [Field k] [Fintype k] {p n : ℕ}
local notation "Ω" => Alg k

/-- At an original geometric parameter the prescribed compact rank is one
precisely when the fibre slope vanishes and the degree is twice its dimension.
The intercept can vary, and the slopes take values in the algebraic closure. -/
theorem geometricRanks_affineLinearFibre (base : EtaleData) (ι : Coeff →+* ℂ)
    (A : Phase k p n) (z : Vec Ω p) (s : Vec Ω n) (c : Ω)
    (full : A.domain z=Set.univ) (linear : ∀ x,A.value z x=dot x s+c) (one : ∀ x,A.unit z x=1)
    (odd : ringChar k≠2) (ψ : AddChar k ℂ) (nt : ψ≠1) (d : ℕ) :
    (base.withGeometricRanks ι).rank A ψ z d=if s=0 ∧ d=2*n then 1 else 0 := by
  classical
  let P : Poly Ω n := (∑ j : Fin n,X j*MvPolynomial.C (s j))+MvPolynomial.C c
  have fibre : A.geometricFibre z=geometricPolynomialPhase Set.univ P := by
    unfold Phase.geometricFibre geometricPolynomialPhase
    congr 1
    · exact funext fun _ ↦ full
    · funext _ x
      simpa only [P,map_add,map_sum,map_mul,eval_X,eval_C,dot] using linear x
    · exact funext fun _ ↦ funext one
  rw [geometricRanks_fibre base ι k p n A ψ z d,fibre]
  by_cases flat : s=0
  · have eq : P=MvPolynomial.C c := by simp [P,flat]
    simp only [eq,flat,true_and]
    exact geometricRanks_constantPhase base odd c d ι ψ
  · rw [ite_eq_right (fun h ↦ flat h.1)]
    exact geometricRanks_vectorPhase base odd s c flat d ι ψ nt

private theorem hasValue_bound (p n b : ℕ) :
    ∃ B,∀ (k : Type) [Field k] [Fintype k] (A : Phase k p n),A.bounded b → ∀ t : Alg k,
      complexity {z | ∃ x ∈ A.domain z,A.value z x=t} B := by
  let m := (p+n)+1
  let a (i : Fin p) : Fin m := (i.castAdd n).castSucc
  let c := m+1+1
  obtain ⟨B,image⟩ := constructibleCoordinateImage_bound m p (b+c+b*c) a
  refine ⟨B,?_⟩
  intro k _ _ A size t
  let f (u : Vec (Alg k) (p+n)) := A.value (front (n:=n) u) (back (m:=p) u)
  let G := functionGraph (joint A.domain) f
  let last := Fin.last (p+n)
  let H : Chart (Alg k) m := ⟨[X last-MvPolynomial.C t],[]⟩
  have small : H.bounded 1 := by
    refine ⟨by simp [H],?_⟩
    intro P hP
    obtain rfl : P=X last-MvPolynomial.C t := by simpa [H] using hP
    exact (totalDegree_sub ..).trans (max_le (by simp) (by simp))
  have graph : complexity G b := size.2.1
  have sectionBound := image (Alg k) (G ∩ H.carrier) (graph.inter (Chart.complexity_carrier small))
  have eq : (fun u : Vec (Alg k) m ↦ u ∘ a) '' (G ∩ H.carrier) =
      {z | ∃ x ∈ A.domain z,A.value z x=t} := by
    ext z
    constructor
    · rintro ⟨u,⟨hg,ht⟩,rfl⟩
      let v := front (n:=1) u
      change back (m:=p) v∈A.domain (front (n:=n) v) ∧ u last=f v at hg
      have value : u last=t := by simpa [H,Chart.carrier,sub_eq_zero] using ht
      exact ⟨back (m:=p) v,hg.1,hg.2.symm.trans value⟩
    · rintro ⟨x,hx,eq⟩
      let y := Fin.append z x
      let u : Vec (Alg k) m := Fin.append y (fun _ : Fin 1 ↦ t)
      have read : front (n:=1) u=y := funext (Fin.append_left y (fun _ : Fin 1 ↦ t))
      have endValue : u last=t := Fin.append_right y (fun _ : Fin 1 ↦ t) 0
      have zval : front (n:=n) y=z := funext (Fin.append_left z x)
      have xval : back (m:=p) y=x := funext (Fin.append_right z x)
      refine ⟨u,⟨?_,?_⟩,?_⟩
      · change back (m:=p) (front (n:=1) u) ∈ A.domain (front (n:=n) (front (n:=1) u)) ∧
          u last = A.value (front (n:=n) (front (n:=1) u)) (back (m:=p) (front (n:=1) u))
        rw [read,zval,xval,endValue]
        exact ⟨hx,eq.symm⟩
      · simpa [H,Chart.carrier,sub_eq_zero] using endValue
      · change front (n:=n) (front (n:=1) u)=z
        rw [read,zval]
  exact eq ▸ sectionBound

/-- The two strata use one budget depending only on the original bounded
family. In particular no degree bound for a separate slope presentation
is needed. Both strata and all their ranks are simultaneous in the degree
and in every nontrivial additive character. -/
theorem geometricRanks_uniformAffineLinearStrata (base : EtaleData) (ι : Coeff →+* ℂ) (b : ℕ) :
    ∃ B,∀ (k : Type) [Field k] [Fintype k] (p n : ℕ) (A : Phase k p n),
      ringChar k≠2 → A.bounded b → ∀ (s : Vec (Alg k) p → Vec (Alg k) n) (c : Vec (Alg k) p → Alg k),
      (∀ z,A.domain z=Set.univ) → (∀ z x,A.value z x=dot x (s z)+c z) → (∀ z x,A.unit z x=1) →
      complexity {z | s z=0} B ∧ complexity {z | s z≠0} B ∧ ∀ z (ψ : AddChar k ℂ),ψ≠1 → ∀ d,
        (base.withGeometricRanks ι).rank A ψ z d=if s z=0 ∧ d=2*n then 1 else 0 := by
  classical
  choose D level using fun j : Fin (b+1) × Fin (b+1) ↦ hasValue_bound j.1.val j.2.val b
  let B := Finset.univ.sup D
  let L := B+B+B*B
  choose C compl using fun i : Fin (b+1) ↦ constructibleComplement_bound i.val L
  refine ⟨max L (Finset.univ.sup C),?_⟩
  intro k _ _ p n A odd size s c full linear one
  have arity := size.1.1
  let i : Fin (b+1) := ⟨p,by omega⟩
  let j : Fin (b+1) × Fin (b+1) := (i,⟨n,by omega⟩)
  let V (t : Alg k) := {z | ∃ x∈A.domain z,A.value z x=t}
  have bound (t : Alg k) : complexity (V t) B :=
    (level j k A size t).enlarge (Finset.le_sup (f:=D) (Finset.mem_univ j))
  have active : {z | s z≠0}=V 0 ∩ V 1 := by
    ext z
    constructor
    · intro hz
      obtain ⟨a,ha⟩ : ∃ a,s z a≠0 := by
        by_contra! dead
        exact hz (funext dead)
      have hit (t : Alg k) : z∈V t := by
        let x : Vec (Alg k) n := Pi.single a ((t-c z)/(s z a))
        refine ⟨x,full z ▸ Set.mem_univ _,?_⟩
        rw [linear]
        change x ⬝ᵥ s z+c z=t
        rw [single_dotProduct]
        field_simp
        ring
      exact ⟨hit 0,hit 1⟩
    · rintro ⟨⟨x,_,hx⟩,⟨y,_,hy⟩⟩ flat
      rw [linear,flat,show dot x (0 : Vec (Alg k) n)=0 from dotProduct_zero _,zero_add] at hx
      rw [linear,flat,show dot y (0 : Vec (Alg k) n)=0 from dotProduct_zero _,zero_add] at hy
      exact zero_ne_one (hx.symm.trans hy)
  have nonzero : complexity {z | s z≠0} L := active ▸ (bound 0).inter (bound 1)
  have zero : complexity {z | s z=0} (C i) := by
    simpa only [Set.compl_ofPred,not_not] using compl i (Alg k) _ nonzero
  exact ⟨zero.enlarge ((Finset.le_sup (f:=C) (Finset.mem_univ i)).trans (le_max_right ..)),
    nonzero.enlarge (le_max_left ..),fun z ψ nt d ↦ geometricRanks_affineLinearFibre base ι A z (s z) (c z)
      (full z) (linear z) (one z) odd ψ nt d⟩

end DimensionGrowth.Fourier
