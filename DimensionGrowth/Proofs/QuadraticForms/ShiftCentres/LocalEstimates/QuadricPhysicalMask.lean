/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayPhysicalSupport
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayPhysicalFamily
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularCentreRows

/-! The original two-scalar phase with the three required nonzero
linear coordinates at the endpoints and at the regular centre. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth
open MaskedRay
variable {k : Type} [Field k] {N : ℕ}

private def maskPoly (k : Type) [Field k] (N : ℕ) : Poly k ((2+(N+3))+(N+3)) :=
  let i := (0 : Fin 3).natAdd N
  let x := xVar (N:=N+1) k i
  let y := xhVar (N:=N+1) k i
  x*y*(aVar (N:=N+1) k 0*x+aVar (N:=N+1) k 1*y)

private theorem maskEval (s : Vec k 2) (h x : Vec k (N+3)) :
    eval (Fin.append (Fin.append s h) x) (maskPoly k N)=
      ((back (m:=N) x:Vec k 3) 0)*(back (m:=N) (x+h):Vec k 3) 0*
      quadricCentreCoefficient (back x) (back h) (s 0) (s 1) := by
  simp [maskPoly,xVar,xhVar,hVar,aVar,quadricCentreCoefficient,back,-Fin.natAdd_eq_addNat]

private def physical (F : Poly k (N+3)) : Twists k (2+(N+3)) (N+3) (N+3) :=
  { MaskedRay.physicalTwists (N:=N+1) F Set.univ with
    domain := fun z ↦ {x | eval (Fin.append z x) (geometric (maskPoly k N))≠0} }

private theorem physicalSize (N : ℕ) : ∃ b, ∀ (k : Type) [Field k] (F : Poly k (N+3)),
    F.IsHomogeneous 3 → (physical F).size b := by
  let n := N+3
  obtain ⟨b,bound⟩ := polynomialTwists_size (2+n) n n (((2+n)+n)+4+1) 4
  refine ⟨b,?_⟩
  intro k _ F hom
  let η := algebraMap k (Alg k)
  let P := geometric (maskPoly k N)
  let U : Chart (Alg k) ((2+n)+n) := ⟨[],[P]⟩
  have xd (i : Fin n) : (xVar (N:=N+1) k i).totalDegree≤1 := by simp [xVar]
  have yd (i : Fin n) : (xhVar (N:=N+1) k i).totalDegree≤1 := (totalDegree_add ..).trans (by simp [xVar,hVar])
  have ad (i : Fin 2) : (aVar (N:=N+1) k i).totalDegree≤1 := by simp [aVar]
  have term (i : Fin 2) (A : Fin n → Poly k ((2+n)+n)) (degs : ∀ j,(A j).totalDegree≤1) :
      (aVar (N:=N+1) k i*aeval A F).totalDegree≤4 := (totalDegree_mul ..).trans (Nat.add_le_add
        (ad i) ((totalDegree_aeval_le (D:=1) F (fun j _ ↦ degs j)).trans (by simpa using hom.totalDegree_le)))
  let i := (0 : Fin 3).natAdd N
  have degMask : (maskPoly k N).totalDegree≤4 := (totalDegree_mul ..).trans (Nat.add_le_add
    ((totalDegree_mul ..).trans (Nat.add_le_add (xd i) (yd i)))
    ((totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add (ad 0) (xd i)))
      ((totalDegree_mul ..).trans (Nat.add_le_add (ad 1) (yd i))))))
  have degP : P.totalDegree≤4 := by simpa only [P,geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective] using degMask
  have eq : joint (physical F).domain=U.carrier := by
    ext t
    change eval (Fin.append (front t) (back t)) P≠0 ↔ _
    rw [show Fin.append (front (n:=n) t) (back (m:=2+n) t)=t from Fin.append_castAdd_natAdd]
    simp [U,Chart.carrier]
    rfl
  refine bound k (physical F) rfl (eq ▸ Chart.complexity_carrier (b:=4) (U:=U) ⟨by simp [U],?_⟩)
    ((totalDegree_add ..).trans (max_le (term 0 _ xd) (term 1 _ yd))) (fun i ↦ (xd i).trans (by decide)) ?_
  · intro Q mem
    obtain rfl : Q=P := by simpa [U] using mem
    exact degP
  · intro σ z x
    change eval (Fin.append (extendVec σ.toRingHom z) (extendVec σ.toRingHom x)) P≠0 ↔ eval (Fin.append z x) P≠0
    rw [←mapAppend,eval_geometric_conjugate,map_ne_zero_iff _ σ.injective]

private theorem physicalFinite (F : Poly k (N+3)) : (physical F).finiteFibres := by
  intro z y
  apply (Set.finite_singleton y).subset
  rintro x ⟨_,hx⟩
  have out : (physical F).D z x=x := by
    ext i
    simp [Twists.D,physical,MaskedRay.physicalTwists,xVar,geometric,-Fin.natAdd_eq_addNat]
  exact out ▸ hx

def quadricPhysicalPair [Fintype k] (F : Poly k (N+3)) (ψ : AddChar k ℂ)
    (h w : Vec k (N+3)) (s : Vec k 2) : ℂ :=
  if s 0*s 1*(s 0+s 1)≠0 then phaseSum ψ {x | (back (m:=N) x : Vec k 3) 0≠0 ∧
    (back (m:=N) (x+h) : Vec k 3) 0≠0 ∧ quadricCentreCoefficient (back x) (back h) (s 0) (s 1)≠0}
    (fun x ↦ s 0*eval x F+s 1*eval (x+h) F+dot w x) else 0

private theorem physicalTrace [Fintype k] (F : Poly k (N+3)) (ψ : AddChar k ℂ) (h w : Vec k (N+3)) (s : Vec k 2)
    (good : s 0*s 1*(s 0+s 1)≠0) :
    extensionSum (physical F).family (Algebra.ofId k (Alg k)) ψ (Fin.append (Fin.append s h) w)=quadricPhysicalPair F ψ h w s := by
  rw [polynomialTwists_trace _ rfl,quadricPhysicalPair,ite_eq_left good]
  have mask (x : Vec k (N+3)) : geomGrid ((physical F).domain (extendVec (algebraMap k (Alg k)) (Fin.append s h))) x ↔
      (back (m:=N) x : Vec k 3) 0≠0 ∧ (back (m:=N) (x+h) : Vec k 3) 0≠0 ∧
      quadricCentreCoefficient (back x) (back h) (s 0) (s 1)≠0 := by
    let η := algebraMap k (Alg k)
    change eval (Fin.append (extendVec η (Fin.append s h)) (extendVec η x)) (map η (maskPoly k N))≠0 ↔ _
    rw [←mapAppend]
    change eval (η ∘ _) (map η (maskPoly k N))≠0 ↔ _
    rw [←MvPolynomial.map_eval,map_ne_zero_iff _ η.injective,maskEval,mul_ne_zero_iff,mul_ne_zero_iff,and_assoc]
  have out (x : Vec k (N+3)) : (fun i ↦ eval (Fin.append (Fin.append s h) x) ((physical F).outputs i))=x := by
    ext i;simp [physical,MaskedRay.physicalTwists,xVar,-Fin.natAdd_eq_addNat]
  unfold phaseSum
  simp only [Set.mem_ofPred_eq,mask,out]
  apply Finset.sum_congr rfl
  intro x _
  rw [show eval (Fin.append (Fin.append s h) x) (physical F).phase=_ from physicalPhase_eval F s h x]

theorem quadricPhysicalPair_highSupport (N L : ℕ) (pos : 0<L) (top : L≤2*(N+3)) :
    let n := N+3
    ∃ (B p₀ A : ℕ),∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k → ∀ (F : Poly k n),F.IsHomogeneous 3 →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∃ S : Vec (Alg k) (n+n) → Set (Vec (Alg k) 2),complexity (joint S) B ∧
        (∀ a,codimAtLeast {z | a∈S z} (L-n)) ∧ ∀ (z : Vec k (n+n)) (s : Vec k 2),
          ¬geomGrid (S (extendVec (algebraMap k (Alg k)) z)) s →
          ‖quadricPhysicalPair F ψ (front z) (back z) s‖≤A*residueSize k^((L-1:ℕ)/2:ℝ) := by
  intro n
  obtain ⟨b,size⟩ := physicalSize N
  obtain ⟨d,p,A,high⟩ := MaskedRay.physicalHighSupport n L b pos top
  refine ⟨(n+n)+2+d,p,A,?_⟩
  intro k _ _ char F hom ψ nt
  obtain ⟨E,cx,cod,off⟩ := high k char _ (physical F) ψ nt (size k F hom) (physicalFinite F)
  obtain ⟨cS,jS⟩ := MaskedRay.physicalScalarFibre_support (show L-n≤n by dsimp [n];omega) E cx cod
  refine ⟨_,cS,jS,?_⟩
  intro z s miss
  by_cases good : s 0*s 1*(s 0+s 1)≠0
  · rw [←physicalTrace F ψ _ _ s good]
    exact off _ (fun hit ↦ miss ((MaskedRay.physicalScalarFibre_grid E z s).mpr hit))
  · rw [quadricPhysicalPair,ite_eq_right good,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end DimensionGrowth
