import Mathlib

-- In a context of depth n, index zero refers to the innermost binder.
inductive TarskiExpTerm (n : ℕ) where
  | var : Fin n → TarskiExpTerm n
  | zero : TarskiExpTerm n
  | one : TarskiExpTerm n
  | add : TarskiExpTerm n → TarskiExpTerm n → TarskiExpTerm n
  | mul : TarskiExpTerm n → TarskiExpTerm n → TarskiExpTerm n
  | neg : TarskiExpTerm n → TarskiExpTerm n
  | exp : TarskiExpTerm n → TarskiExpTerm n

-- Falsity, implication and universal quantification suffice for classical first-order logic.
inductive TarskiExpFormula : ℕ → Type where
  | falsum {n : ℕ} : TarskiExpFormula n
  | equal {n : ℕ} : TarskiExpTerm n → TarskiExpTerm n → TarskiExpFormula n
  | le {n : ℕ} : TarskiExpTerm n → TarskiExpTerm n → TarskiExpFormula n
  | imp {n : ℕ} : TarskiExpFormula n → TarskiExpFormula n → TarskiExpFormula n
  | all {n : ℕ} : TarskiExpFormula (n + 1) → TarskiExpFormula n

noncomputable def TarskiExpTerm.eval {n : ℕ} (env : Fin n → ℝ) : TarskiExpTerm n → ℝ
  | .var i => env i
  | .zero => 0
  | .one => 1
  | .add s t => TarskiExpTerm.eval env s + TarskiExpTerm.eval env t
  | .mul s t => TarskiExpTerm.eval env s * TarskiExpTerm.eval env t
  | .neg t => -TarskiExpTerm.eval env t
  | .exp t => Real.exp (TarskiExpTerm.eval env t)

def TarskiExpFormula.holds : {n : ℕ} → TarskiExpFormula n → (Fin n → ℝ) → Prop
  | _, .falsum, _ => False
  | _, .equal s t, env => TarskiExpTerm.eval env s = TarskiExpTerm.eval env t
  | _, .le s t, env => TarskiExpTerm.eval env s ≤ TarskiExpTerm.eval env t
  | _, .imp p q, env => TarskiExpFormula.holds p env → TarskiExpFormula.holds q env
  | _, .all p, env =>
      ∀ x : ℝ, TarskiExpFormula.holds p (fun i => Fin.cases (motive := fun _ => ℝ) x env i)

-- Each prefix tag has fixed arity. Tag zero is followed by a variable index.
def TarskiExpTerm.tokens {n : ℕ} : TarskiExpTerm n → List ℕ
  | .var i => [0, i.val]
  | .zero => [1]
  | .one => [2]
  | .add s t => 3 :: (TarskiExpTerm.tokens s ++ TarskiExpTerm.tokens t)
  | .mul s t => 4 :: (TarskiExpTerm.tokens s ++ TarskiExpTerm.tokens t)
  | .neg t => 5 :: TarskiExpTerm.tokens t
  | .exp t => 6 :: TarskiExpTerm.tokens t

def TarskiExpFormula.tokens : {n : ℕ} → TarskiExpFormula n → List ℕ
  | _, .falsum => [7]
  | _, .equal s t => 8 :: (TarskiExpTerm.tokens s ++ TarskiExpTerm.tokens t)
  | _, .le s t => 9 :: (TarskiExpTerm.tokens s ++ TarskiExpTerm.tokens t)
  | _, .imp p q => 10 :: (TarskiExpFormula.tokens p ++ TarskiExpFormula.tokens q)
  | _, .all p => 11 :: TarskiExpFormula.tokens p

def TarskiExpSentence.code (sentence : TarskiExpFormula 0) : ℕ :=
  Encodable.encode (TarskiExpFormula.tokens sentence)

def wishpool_target_prop : Prop :=
  ∃ accepts : ℕ → Bool, Computable accepts ∧
    ∀ code : ℕ, accepts code = true ↔
      ∃ sentence : TarskiExpFormula 0,
        TarskiExpSentence.code sentence = code ∧
          TarskiExpFormula.holds sentence Fin.elim0
