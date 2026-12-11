/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentCover
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Affine components of a constructible set from the degree cover of its
homogenized cone. The first coordinate is the homogenizing parameter. -/

public noncomputable section
open MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace DimensionGrowth.FourierConstructibleCurve
variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}

private def chartPoints (P : Ideal (Poly k (n+1))) : Set (Vec k n) :=
  {x | Fin.cons 1 x ∈ zeroLocus k P}

omit [IsAlgClosed k] in
private theorem liftTest (f : Poly k n) : ∃ (d : ℕ) (H : Poly k (n+1)),
    H.IsHomogeneous d ∧ ∀ x : Vec k n, eval (Fin.cons 1 x) H = eval x f := by
  obtain ⟨H,hom,read⟩ := homogeneous_test_on_pivot (0 : Fin (n+1)) (rename Fin.succ f)
  exact ⟨_,H,hom,fun x ↦ (read (Fin.cons 1 x) (Fin.cons_zero ..)).trans
    (by rw [eval_rename]; exact congrArg (fun z ↦ eval z f) (funext fun i ↦ by simp))⟩

private theorem chartTest {P : Ideal (Poly k (n+1))} (proj : IsProjectiveIdeal P) (away : X 0 ∉ P)
    {f : Poly k n} {d : ℕ} {H : Poly k (n+1)} (hom : H.IsHomogeneous d)
    (read : ∀ x : Vec k n, eval (Fin.cons 1 x) H = eval x f) :
    f ∈ vanishingIdeal k (chartPoints P) ↔ H ∈ P := by
  refine ⟨fun van ↦ ?_, fun mem x hx ↦ (read x).symm.trans (hx _ mem)⟩
  let V : Set (Vec k (n+1)) := {z | eval z H=0}
  apply vanishingIdeal_le_prime_of_open P proj.2.1 (X 0) away V _ (show H ∈ vanishingIdeal k V from fun _ h ↦ h)
  intro z hz nz
  simp only [eval_X] at nz
  let w := (z 0)⁻¹ • z
  have head : w 0 = 1 := by simp [w,nz]
  have norm : Fin.cons 1 (Fin.tail w) = w := by rw [← head,Fin.cons_self_tail]
  have on : Fin.tail w ∈ chartPoints P := by
    change Fin.cons 1 (Fin.tail w) ∈ zeroLocus k P
    rw [norm]
    exact homogeneous_zeroLocus_smul P proj.1 hz _
  have eq := (read (Fin.tail w)).trans (van _ on)
  rw [norm,show w = (z 0)⁻¹ • z from rfl,hom.eval_smul] at eq
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (inv_ne_zero nz))

private theorem chartPrime {P : Ideal (Poly k (n+1))} (proj : IsProjectiveIdeal P) (away : X 0 ∉ P) :
    (vanishingIdeal k (chartPoints P)).IsPrime := by
  constructor
  · intro eq
    have van : (1 : Poly k n) ∈ vanishingIdeal k (chartPoints P) := eq ▸ Submodule.mem_top
    exact proj.2.1.ne_top ((Ideal.eq_top_iff_one P).mpr ((chartTest proj away
      (isHomogeneous_one (Fin (n+1)) k) (fun _ ↦ by simp)).mp van))
  · intro f g h
    obtain ⟨d,F,homF,readF⟩ := liftTest f
    obtain ⟨e,G,homG,readG⟩ := liftTest g
    have mem : F*G ∈ P := (chartTest proj away (homF.mul homG) (f := f*g) (fun x ↦ by
      simp only [map_mul,readF,readG])).mp h
    exact (proj.2.1.mem_or_mem mem).imp ((chartTest proj away homF readF).mpr)
      ((chartTest proj away homG readG).mpr)

private def cone (S : Set (Vec k n)) : Set (Vec k (n+1)) :=
  {z | ∃ x ∈ S, ∃ t : k, z = t • Fin.cons 1 x}

omit [IsAlgClosed k] in
private theorem cone_scale (S : Set (Vec k n)) (t : k) (z : Vec k (n+1)) (hz : z ∈ cone S) :
    t • z ∈ cone S := by
  obtain ⟨x,hx,u,rfl⟩ := hz
  exact ⟨x,hx,t*u,smul_smul ..⟩

private theorem cone_complexity (n b : ℕ) : ∃ D, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (S : Set (Vec k n)), complexity S b → complexity (cone S) D := by
  obtain ⟨D,uniform⟩ := parametrizedImage_complexity n 1 (n+1) b 2
  refine ⟨D,fun k _ _ S cx ↦ ?_⟩
  let t : Poly k (n+1) := X (Fin.natAdd n (0 : Fin 1))
  let F : Fin (n+1) → Poly k (n+1) := Fin.cons t (fun i : Fin n ↦ t * X (Fin.castAdd 1 i))
  have val (x : Vec k n) (u : Vec k 1) :
      (fun i ↦ eval (Fin.append x u) (F i)) = u 0 • Fin.cons 1 x := by
    funext i
    cases i using Fin.cases with
    | zero => simp [F,t,-Fin.natAdd_eq_addNat]
    | succ j => simp [F,t,-Fin.natAdd_eq_addNat]
  have eq : parametrizedImage S F = cone S := by
    ext z
    constructor
    · rintro ⟨x,hx,u,h⟩
      exact ⟨x,hx,u 0,h.symm.trans (val x u)⟩
    · rintro ⟨x,hx,u,rfl⟩
      exact ⟨x,hx,fun _ ↦ u,val x (fun _ ↦ u)⟩
  rw [← eq]
  apply uniform k S F cx
  intro i
  cases i using Fin.cases with
  | zero => simp [F,t]
  | succ j => exact (totalDegree_mul ..).trans (by simp [t])

omit [IsAlgClosed k] in
private theorem chartIdeal_contains (S : Set (Vec k n)) {P : Ideal (Poly k (n+1))}
    (inside : vanishingIdeal k (cone S) ≤ P) : vanishingIdeal k S ≤ vanishingIdeal k (chartPoints P) := by
  intro f van
  obtain ⟨d,H,hom,read⟩ := liftTest f
  have vanH : H ∈ vanishingIdeal k (cone S) := by
    rw [mem_vanishingIdeal_iff]
    intro z hz
    obtain ⟨x,hx,t,repr⟩ := hz
    simp only [aeval_eq_eval,repr,hom.eval_smul,read,show eval x f = 0 from van x hx,mul_zero]
  have inP : H ∈ P := inside vanH
  rw [mem_vanishingIdeal_iff]
  intro x hx
  change eval x f = 0
  rw [← read x]
  exact hx H inP

/-- Homogenization and Bézout bound the number of all minimal primes of the
affine closure uniformly in the coefficients, characteristic, and dimension of the set. -/
theorem minimalPrimeCount_bound (b n : ℕ) : ∃ C : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (S : Set (Vec k n)), complexity S b → Nat.card (vanishingIdeal k S).minimalPrimes ≤ C := by
  obtain ⟨D,complex⟩ := cone_complexity n b
  refine ⟨(n+1)*(D*(D+1)^D),fun k _ _ S cx ↦ ?_⟩
  let I := vanishingIdeal k S
  obtain ⟨l,budget,prop,cover⟩ := constructibleCone_nonzeroDegreeCover (cone S) (complex k S cx)
    (fun t _ z hz ↦ cone_scale S t z hz)
  let P (j : Fin l.length) := (l.get j).1
  let J (j : Fin l.length) := vanishingIdeal k (chartPoints (P j))
  have inside (j) := chartIdeal_contains S (prop _ (l.get_mem j)).1
  have hits (x : Vec k n) (hx : x ∈ S) : ∃ j, x ∈ chartPoints (P j) := by
    obtain ⟨t,mem,on⟩ := cover (Fin.cons 1 x) ⟨x,hx,1,(one_smul _ _).symm⟩
      (fun h ↦ one_ne_zero (congrFun h 0))
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    exact ⟨j,on⟩
  have find (Q : I.minimalPrimes) : ∃ j, J j ≤ Q.val := by
    by_contra! none
    choose f mem out using fun j ↦ not_le_iff_exists_mem_notMem.mp (none j)
    have prod : ∏ j, f j ∈ I := by
      intro x hx
      obtain ⟨j,hj⟩ := hits x hx
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (mem j x hj)
    obtain ⟨j,_,inQ⟩ := Q.property.isPrime.prod_mem_iff.mp (Q.property.le prod)
    exact out j inQ
  choose j below using find
  have eq (Q : I.minimalPrimes) : J (j Q) = Q.val := by
    have away : X 0 ∉ P (j Q) := by
      intro mem
      have bot : (1 : Poly k n) ∈ J (j Q) := by
        intro x hx
        exact (one_ne_zero (by simpa using hx (X 0) mem : (1:k)=0)).elim
      exact Q.property.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (below Q bot))
    exact (below Q).antisymm (Q.property.2 ⟨chartPrime (prop _ (l.get_mem _)).2.1 away,inside _⟩ (below Q))
  have inj : Function.Injective j := fun x y same ↦ Subtype.ext ((eq x).symm.trans (same ▸ eq y))
  have len : l.length ≤ (l.map (fun t ↦ t.2.2)).sum := by
    simpa only [List.length_map] using List.length_le_sum_of_one_le (l.map (fun t ↦ t.2.2)) (by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
      exact (prop t ht).2.2.1)
  exact (Nat.card_le_card_of_injective j inj).trans ((Nat.card_fin _).le.trans (len.trans budget))

end DimensionGrowth.FourierConstructibleCurve
