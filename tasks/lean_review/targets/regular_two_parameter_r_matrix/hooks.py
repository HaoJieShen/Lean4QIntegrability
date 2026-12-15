"""Replay the equivalence and separation proofs against the registered criterion."""

from pathlib import Path

from criterion_review.evaluate import compare
from model_review.evaluate import require

from ...checks import prove
from ...controls import each, patch_definition, patches
from ...packet import mapping, module_source
from ...pipeline import fingerprint

FOLDER = Path(__file__).resolve().parent


def template(name, boundary):
    return FOLDER / "Checks.lean"


def variant_sources(name, variant, boundary):
    module = mapping(name)["module"]
    source = module_source(module)
    if variant == "drop_strict":
        source = patch_definition(
            source, "Satisfies", " ∧ strictPart (density C 0) ≠ 0", "", variant
        )
    elif variant == "threshold_three":
        bond = "Lean4QIntegrability.Criteria.ReshetikhinCondition.Basic"
        modified = patch_definition(
            module_source(bond), "IsBondDensity", "(h₂ : 2 ≤ N),\n"
            "    Chain.translationSum .periodic h₂", "(h₃ : 3 ≤ N),\n"
            "    Chain.translationSum .periodic ((by decide : 2 ≤ 3).trans h₃)", variant
        )
        return {bond: modified, module: source}
    elif variant == "sizewise_density":
        source = patch_definition(
            source, "Applicable", "ReshetikhinCondition.Applicable H",
            "(2 ≤ H.dim ∧ (∀ m : ℕ, ∃ N ∈ H.sizes, m ≤ N) ∧\n"
            "    ∀ N (hN : N ∈ H.sizes) (h₂ : 2 ≤ N), ∃ a : Op (Fin H.dim) (Fin 2),\n"
            "      a.IsHermitian ∧ Chain.translationSum .periodic h₂ a = H.hamiltonian N hN)",
            variant,
        )
    elif variant == "move_one":
        one = "∀ h : 1 ∈ H.sizes, (H.hamiltonian 1 h).IsHermitian"
        source = patch_definition(source, "Applicable", " ∧ " + one, "", variant)
        source = patch_definition(
            source, "criterion", "property := Satisfies",
            f"property := fun H => ({one}) ∧ Satisfies H", variant
        )
    else:
        raise ValueError(f"Unknown mutation: {variant}")
    return {module: source}


def proof(filename):
    common = "Fixtures" if filename in ("Baseline", "DropStrict") else "Rational"
    return "\n".join(
        (FOLDER / f"{stem}.lean.in").read_text() for stem in (common, filename)
    )


def baseline_proofs(name, boundary):
    return [proof("Baseline"), proof("Cases")]


def controls(name, boundary):
    cases = {
        "threshold_three": ("thresholdRejected", "Threshold"),
        "sizewise_density": ("parityOutside", "Sizewise"),
        "move_one": ("lengthOne", "MoveOne"),
        "drop_strict": ("zeroFails", "DropStrict"),
    }

    def check(variant):
        baseline, filename = cases[variant]
        return {
            "patch": patches(name, variant, boundary),
            "baseline_evidence": baseline,
            "result": "caught",
            "axioms": prove(name, proof(filename), variant, boundary),
        }

    return each(cases, check)


def finish(name, run):
    structure = compare([{"answer": run.blind}, run.control])
    require(not structure["property"]["same_structure"], "The strict-part control was missed")
    candidate = run.audit["candidate"]
    entry = run.plan["candidate"]
    theorems = entry["theorems"]
    witnessed = bool(theorems) and fingerprint(candidate) == entry["sha256"] and all(
        theorem in run.result["kernel"]["axioms"] for theorem in theorems
    )
    return {
        "blind_control": structure,
        "candidate": {"input": candidate, "witness": theorems if witnessed else []},
    }
