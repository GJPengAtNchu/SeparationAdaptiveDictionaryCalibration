"""Failure cases for the Section 6 covariance and matching checks."""
import importlib.util
from pathlib import Path

import numpy as np
import pytest

path = Path(__file__).resolve().parents[1] / "scripts" / "verify_article.py"
spec = importlib.util.spec_from_file_location("article", path)
article = importlib.util.module_from_spec(spec)
spec.loader.exec_module(article)


def test_matching_relabels_components_with_their_atoms():
    a = np.array([0., .8, .1])
    b = a[[2, 0, 1]] + .01
    rho = np.sqrt(2.) * np.sin(.01)
    assert article.compare_components(a, b, .5*np.eye(2), rho) == 8
    with pytest.raises(AssertionError):
        article.compare_components(a, b, .5*np.eye(2), 0.0)


def test_margin_uses_smallest_eigenvalue_and_strict_scale():
    a = np.array([0., .8])
    with pytest.raises(ValueError, match="margin"):
        article.compare_components(a, a, np.array([[.5, .4], [.4, .5]]), 0.)
    with pytest.raises(ValueError, match="margin"):
        article.compare_components(a, a + .12, np.eye(2), np.sqrt(2.)*np.sin(.12))
