/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRegularSingularRays
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticGaussScaling
import all DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeQuadraticEvaluation
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.Pencil

/-! Tangent integration along a nonzero ray in the two normal coordinates.
The quadratic member can be singular. When the two linear twists descend to
its quotient the three scale coefficients are obtained using arbitrary lifts. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.Pencil
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

omit [Fintype k] in
private theorem asDot {n : ℕ} (x y : Vec k n) : dot x y = x ⬝ᵥ y := rfl

/-- Both endpoint determinants on a barycentre slice. -/
def rayEndpointPair (P : Pencil k m) (p : Vec k 2) (r : k) (v : Vec k 2) : Prop :=
  ZeroCentre.regularMember P (v-r • p) ∧ ZeroCentre.regularMember P (v+(1-r) • p)

def rayGauss (ψ : AddChar k ℂ) (P : Pencil k m) (q : Vec k 2) : ℂ :=
  ∑ x : Vec k m,ψ (quad (P.matrix q) x)

/-- The unnormalized tangent sum at one nonzero normal centre. -/
def rayTangentSum (ψ : AddChar k ℂ) (F : Poly k (m+2)) (q : Vec k 2) (σ t : k)
    (v : Vec k m) (l : Vec k 2) : ℂ :=
  ∑ x : Vec k m, ψ (σ*eval (Fin.append x (t • q)) F + dot v x + dot l (t • q))

omit [Fintype k] in
private theorem rayPhase (P : Pencil k m) {F : Poly k (m+2)}
    (model : ∀ x u,eval (Fin.append x u) F = quad (P.matrix u) x +
      dot (fun i ↦ eval u (P.b i)) x + eval u P.C)
    (q : Vec k 2) (σ t : k) (v : Vec k m) (l : Vec k 2) (x : Vec k m) :
    σ*eval (Fin.append x (t • q)) F + dot v x + dot l (t • q) =
      (σ*t^3*eval q P.C + t*dot l q) + (quad ((σ*t) • P.matrix q) x +
        dot ((σ*t^2) • (fun i ↦ eval q (P.b i)) + v) x) := by
  rw [model,Pencil.matrix_smul,Pencil.quad_smul_matrix,Pencil.quad_smul_matrix,P.cubic.eval_smul]
  have hb : (fun i ↦ eval (t • q) (P.b i)) = t^2 • (fun i ↦ eval q (P.b i)) :=
    funext fun i ↦ (P.bquad i).eval_smul _ _
  rw [hb]
  simp only [asDot,smul_dotProduct,dotProduct_smul,add_dotProduct,smul_eq_mul]
  ring

/-- A nonzero restriction of the actual linear twist to the radical kills
this slice, for every value of the normal frequencies. -/
theorem rayTangent_offRadical (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (P : Pencil k m) {F : Poly k (m+2)} (model : ∀ x u,eval (Fin.append x u) F =
      quad (P.matrix u) x + dot (fun i ↦ eval u (P.b i)) x + eval u P.C)
    (q : Vec k 2) (σ t : k) (v : Vec k m) (l : Vec k 2)
    (bad : ∃ w,(P.matrix q) *ᵥ w=0 ∧ dot ((σ*t^2) • (fun i ↦ eval q (P.b i)) + v) w≠0) :
    rayTangentSum ψ F q σ t v l = 0 := by
  obtain ⟨w,ker,twist⟩ := bad
  have sym := (P.sym₀.smul (q 0)).add (P.sym₁.smul (q 1))
  have vanish := (quadratic_rank_radical ψ nt odd ((σ*t) • P.matrix q) (sym.smul _) _).2
    ⟨w,by rw [smul_mulVec,ker,smul_zero],twist⟩
  calc
    _ = ψ (σ*t^3*eval q P.C+t*dot l q) * phaseSum ψ Set.univ
        (fun x ↦ quad ((σ*t) • P.matrix q) x + dot ((σ*t^2) • (fun i ↦ eval q (P.b i)) + v) x) := by
      simp only [rayTangentSum,rayPhase P model,phaseSum,Set.mem_univ,ite_true,AddChar.map_add_eq_mul,mul_sum]
    _ = 0 := by rw [vanish,mul_zero]

/-- The actual tangent sum, compatible or otherwise, costs at most
the rank-r Gaussian norm q^(m-r/2). -/
theorem rayTangent_norm_le (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (P : Pencil k m) {F : Poly k (m+2)} (model : ∀ x u,eval (Fin.append x u) F =
      quad (P.matrix u) x + dot (fun i ↦ eval u (P.b i)) x + eval u P.C)
    (q : Vec k 2) {σ t : k} (nonzero : σ*t≠0) (v : Vec k m) (l : Vec k 2) :
    ‖rayTangentSum ψ F q σ t v l‖ ≤ residueSize k^((m:ℝ)-(P.matrix q).rank/2) := by
  let A := (σ*t) • P.matrix q
  let V := (σ*t^2) • (fun i ↦ eval q (P.b i))+v
  have bounds := quadratic_rank_radical ψ nt odd A (((P.sym₀.smul _).add (P.sym₁.smul _)).smul _) V
  have coeff : A.rank=(P.matrix q).rank := rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nonzero)
  have split : rayTangentSum ψ F q σ t v l = ψ (σ*t^3*eval q P.C+t*dot l q) *
      phaseSum ψ Set.univ (fun x ↦ quad A x + dot V x) := by
    simp only [rayTangentSum,rayPhase P model,phaseSum,Set.mem_univ,ite_true,AddChar.map_add_eq_mul,mul_sum,A,V]
  rw [split,norm_mul,AddChar.norm_apply,one_mul,←coeff]
  by_cases compatible : ∀ w,A *ᵥ w=0 → dot V w=0
  · exact (bounds.1 compatible).le
  · push Not at compatible
    rw [bounds.2 compatible,norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- At a free scale both twists have lifts under the singular member.
The reciprocal coefficient is the quadratic value on the quotient, also at
rank four. The quadratic character has the parity of the actual rank. -/
theorem rayTangent_freeScale (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (P : Pencil k m) {F : Poly k (m+2)} (model : ∀ x u,eval (Fin.append x u) F =
      quad (P.matrix u) x + dot (fun i ↦ eval u (P.b i)) x + eval u P.C)
    (q : Vec k 2) {σ t : k} (nz : σ*t≠0) (v : Vec k m) (l : Vec k 2) (b y : Vec k m)
    (liftB : (P.matrix q) *ᵥ b = fun i ↦ eval q (P.b i)) (liftV : (P.matrix q) *ᵥ y=v) :
    rayTangentSum ψ F q σ t v l =
      ψ (σ*t^3*(eval q P.C - quad (P.matrix q) b/4) +
        t*(dot l q - dot b v/2) - quad (P.matrix q) y/(4*(σ*t))) *
      ((quadraticChar k (σ*t):ℂ)^(P.matrix q).rank * rayGauss ψ P q) := by
  let A := P.matrix q
  have sym : A.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  let c := σ*t
  let twistScale := σ*t^2
  let u := twistScale • b+y
  let e := (2*c)⁻¹
  let phase := σ*t^3*(eval q P.C - quad A b/4) + t*(dot l q-dot b v/2) - quad A y/(4*c)
  have pre : A *ᵥ u = twistScale • (fun i ↦ eval q (P.b i)) + v := by
    change (P.matrix q) *ᵥ (twistScale • b+y) = _
    rw [mulVec_add,mulVec_smul,liftB,liftV]
  have expn : quad A u = twistScale^2*quad A b+2*twistScale*dot b v+quad A y := by
    rw [Pencil.quad_expand A sym,show A *ᵥ y=v from liftV]
  have term (x : Vec k m) : σ*eval (Fin.append x (t • q)) F+dot v x+dot l (t • q) =
      phase+c*quad A (x+e • u) := by
    rw [rayPhase P model,Pencil.quad_smul_matrix,quad_translate A sym,expn,pre]
    dsimp only [phase,e,c,twistScale,A]
    have ns := left_ne_zero_of_mul nz
    have nt' := right_ne_zero_of_mul nz
    rw [show (4:k)=2*2 by ring]
    field_simp [ns,nt',Ring.two_ne_zero odd]
    ring
  calc
    _ = ψ phase * ∑ x : Vec k m,ψ (c*quad A (x+e • u)) := by
      simp only [rayTangentSum,term,AddChar.map_add_eq_mul,mul_sum]
    _ = ψ phase * ∑ x : Vec k m,ψ (c*quad A x) := congrArg (ψ phase*·)
      (Equiv.sum_comp (Equiv.addRight (e • u)) (fun x ↦ ψ (c*quad A x)))
    _ = _ := by rw [quadraticGauss_rankScaling ψ nt odd A sym c nz]; rfl

/-- Unless both frequency equations already hold at U=0, at most two
values of U can kill the linear and reciprocal scale coefficients. Here
A*y is the original tangent frequency and A*d its increment along U. -/
theorem rayTangent_exceptionalScalars (P : Pencil k m) (q : Vec k 2) (b y d : Vec k m)
    (l e : Vec k 2) (outside : dot l q - dot b ((P.matrix q) *ᵥ y)/2 ≠ 0 ∨ quad (P.matrix q) y ≠ 0) :
    (univ.filter fun u : k ↦
      dot (u • e+l) q - dot b ((P.matrix q) *ᵥ (u • d+y))/2=0 ∧
      quad (P.matrix q) (u • d+y)=0).card ≤ 2 := by
  let A := P.matrix q
  have sym : A.IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  let Y := univ.filter fun u : k ↦ dot (u • e+l) q-dot b (A *ᵥ (u • d+y))/2=0 ∧ quad A (u • d+y)=0
  have count (f : Polynomial k) (nz : f.eval 0≠0) (deg : f.natDegree≤2) (roots : ∀ u∈Y,f.eval u=0) :
      Y.card≤2 := by
    have nf : f≠0 := fun zero ↦ nz (zero ▸ Polynomial.eval_zero)
    apply (card_le_card (t:=f.roots.toFinset) ?_).trans ((Multiset.toFinset_card_le _).trans (f.card_roots'.trans deg))
    exact fun u hu ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nf).mpr (roots u hu))
  rcases outside with lin | recip
  · let f : Polynomial k := .C (dot l q-dot b (A *ᵥ y)/2) + .C (dot e q-dot b (A *ᵥ d)/2)*.X
    apply count f (by simpa [f,A] using lin) (by dsimp [f]; compute_degree; omega)
    intro u hu
    have value := (mem_filter.mp hu).2.1
    simp only [asDot,mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,
      smul_eq_mul] at value
    simp only [f,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,asDot]
    linear_combination value
  · let f : Polynomial k := .C (quad A y) + .C (2*dot d (A *ᵥ y))*.X + .C (quad A d)*.X^2
    apply count f (by simpa [f,A] using recip) (by dsimp [f]; compute_degree)
    intro u hu
    have value := (mem_filter.mp hu).2.2
    rw [Pencil.quad_expand A sym] at value
    simp only [f,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
    linear_combination value

end DimensionGrowth.Pencil
