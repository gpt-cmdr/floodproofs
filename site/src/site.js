/* Theme toggle (Day Paper / Night Survey) and Paper Hub live search.
   No dependencies, no network. Loaded from the same origin (CSP script-src 'self').
   Progressive enhancement: every Paper Hub entry is real HTML and is visible with JavaScript disabled. */
'use strict';

(function () {
  var root = document.documentElement;
  root.classList.add('js');
  var saved = null;
  try { saved = localStorage.getItem('theme'); } catch (error) { saved = null; }
  if (saved === 'dark' || saved === 'light') { root.setAttribute('data-theme', saved); }

  function currentTheme() {
    var explicit = root.getAttribute('data-theme');
    if (explicit) { return explicit; }
    var systemDark = window.matchMedia && window.matchMedia('(prefers-color-scheme: dark)').matches;
    return systemDark ? 'dark' : 'light';
  }

  function initTheme() {
    var button = document.getElementById('theme');
    if (!button) { return; }
    function label() { button.textContent = currentTheme() === 'dark' ? 'Day Paper' : 'Night Survey'; }
    label();
    button.addEventListener('click', function () {
      var next = currentTheme() === 'dark' ? 'light' : 'dark';
      root.setAttribute('data-theme', next);
      try { localStorage.setItem('theme', next); } catch (error) { /* private mode */ }
      label();
    });
  }

  function initHub() {
    var input = document.getElementById('paper-search');
    var shelf = document.getElementById('shelf');
    if (!input || !shelf) { return; }
    var heroInput = document.getElementById('hero-search');
    var heroForm = heroInput ? heroInput.closest('form') : null;
    var heroStatus = document.getElementById('hero-search-status');
    var navInput = document.getElementById('nav-search');
    var navForm = navInput ? navInput.closest('form') : null;
    var hubHeading = document.getElementById('hub-h');
    var rows = Array.prototype.slice.call(shelf.querySelectorAll('.paper-row'));
    var chips = Array.prototype.slice.call(document.querySelectorAll('.chip-btn'));
    var statLinks = Array.prototype.slice.call(document.querySelectorAll('a.stat[data-filter]'));
    var count = document.getElementById('hub-count');
    var empty = document.getElementById('hub-empty');
    var category = 'all';

    var hay = rows.map(function (row) {
      return (row.textContent + ' ' + (row.getAttribute('data-tags') || '')).toLowerCase();
    });

    function syncInputs(val, source) {
      [input, heroInput, navInput].forEach(function (el) {
        if (el && el !== source && el.value !== val) { el.value = val; }
      });
    }

    function apply() {
      var raw = input.value.trim();
      var tokens = raw.toLowerCase().split(/\s+/).filter(Boolean);
      var shown = 0;
      rows.forEach(function (row, i) {
        var ok = category === 'all' || row.getAttribute('data-cat') === category;
        for (var t = 0; ok && t < tokens.length; t += 1) {
          if (hay[i].indexOf(tokens[t]) === -1) { ok = false; }
        }
        row.hidden = !ok;
        if (ok) { shown += 1; }
      });
      if (count) { count.textContent = shown + ' of ' + rows.length + ' entries'; }
      if (empty) { empty.hidden = shown !== 0; }
      if (heroStatus) {
        heroStatus.textContent = raw
          ? (shown + ' of ' + rows.length + ' matching entries — press Enter or click Find papers to jump to results')
          : '';
      }
      chips.forEach(function (chip) {
        chip.setAttribute('aria-pressed', chip.getAttribute('data-cat') === category ? 'true' : 'false');
      });
    }

    function setCategory(next) {
      category = next || 'all';
      apply();
    }

    function jumpToShelf(event) {
      if (event) { event.preventDefault(); }
      apply();
      if (hubHeading && typeof hubHeading.scrollIntoView === 'function') {
        hubHeading.scrollIntoView({ behavior: 'smooth', block: 'start' });
      }
      input.focus();
    }

    [input, heroInput, navInput].forEach(function (el) {
      if (!el) { return; }
      el.addEventListener('input', function () {
        syncInputs(el.value, el);
        apply();
      });
      el.addEventListener('keydown', function (event) {
        if (event.key === 'Escape') {
          el.value = '';
          syncInputs('', el);
          apply();
        }
      });
    });
    if (heroForm) { heroForm.addEventListener('submit', jumpToShelf); }
    if (navForm) { navForm.addEventListener('submit', jumpToShelf); }

    chips.forEach(function (chip) {
      chip.addEventListener('click', function () { setCategory(chip.getAttribute('data-cat')); });
    });
    statLinks.forEach(function (link) {
      link.addEventListener('click', function () { setCategory(link.getAttribute('data-filter')); });
    });

    var q = '';
    try { q = new URLSearchParams(window.location.search).get('q') || ''; } catch (error) { q = ''; }
    if (q) {
      input.value = q;
      syncInputs(q, input);
    }
    apply();
    if (q && hubHeading && typeof hubHeading.scrollIntoView === 'function') {
      hubHeading.scrollIntoView({ block: 'start' });
    }
  }

  function initProofsSearch() {
    var input = document.getElementById('proofs-search');
    if (!input) { return; }
    var rows = Array.prototype.slice.call(document.querySelectorAll('tr[data-proof-row]'));
    var count = document.getElementById('proofs-count');
    var empty = document.getElementById('proofs-empty');
    var hay = rows.map(function (row) {
      return ((row.getAttribute('data-search') || '') + ' ' + row.textContent).toLowerCase();
    });

    function apply() {
      var tokens = input.value.toLowerCase().split(/\s+/).filter(Boolean);
      var shown = 0;
      rows.forEach(function (row, i) {
        var ok = true;
        for (var t = 0; ok && t < tokens.length; t += 1) {
          if (hay[i].indexOf(tokens[t]) === -1) { ok = false; }
        }
        row.hidden = !ok;
        if (ok) { shown += 1; }
      });
      if (count) { count.textContent = shown + ' of ' + rows.length + ' proof packs'; }
      if (empty) { empty.hidden = shown !== 0; }
    }

    input.addEventListener('input', apply);
    input.addEventListener('keydown', function (event) {
      if (event.key === 'Escape') { input.value = ''; apply(); }
    });
    apply();
  }

  function initPubSearch() {
    var input = document.getElementById('pub-search');
    var shelf = document.getElementById('pub-shelf');
    if (!input || !shelf) { return; }
    var rows = Array.prototype.slice.call(shelf.querySelectorAll('.paper-row'));
    var count = document.getElementById('pub-count');
    var empty = document.getElementById('pub-empty');
    var hay = rows.map(function (row) {
      return (row.textContent + ' ' + (row.getAttribute('data-tags') || '')).toLowerCase();
    });

    function apply() {
      var tokens = input.value.toLowerCase().split(/\s+/).filter(Boolean);
      var shown = 0;
      rows.forEach(function (row, i) {
        var ok = true;
        for (var t = 0; ok && t < tokens.length; t += 1) {
          if (hay[i].indexOf(tokens[t]) === -1) { ok = false; }
        }
        row.hidden = !ok;
        if (ok) { shown += 1; }
      });
      if (count) { count.textContent = shown + ' of ' + rows.length + ' entries'; }
      if (empty) { empty.hidden = shown !== 0; }
    }

    input.addEventListener('input', apply);
    input.addEventListener('keydown', function (event) {
      if (event.key === 'Escape') { input.value = ''; apply(); }
    });
    apply();
  }

  function initSlashShortcut() {
    document.addEventListener('keydown', function (event) {
      if (event.key !== '/' || event.ctrlKey || event.metaKey || event.altKey) { return; }
      var el = document.activeElement;
      var tag = el && el.tagName ? el.tagName.toLowerCase() : '';
      if (tag === 'input' || tag === 'textarea' || tag === 'select' || (el && el.isContentEditable)) { return; }
      var target = document.getElementById('hero-search')
        || document.getElementById('proofs-search')
        || document.getElementById('skills-search')
        || document.getElementById('pub-search')
        || document.getElementById('paper-search')
        || document.getElementById('nav-search');
      if (!target) { return; }
      event.preventDefault();
      target.focus();
      target.select();
    });
  }

  function initPrint() {
    var btn = document.getElementById('print-paper');
    if (!btn) { return; }
    btn.addEventListener('click', function () {
      window.print();
    });
  }

  function initCopy() {
    if (!navigator.clipboard || typeof navigator.clipboard.writeText !== 'function') { return; }
    var buttons = document.querySelectorAll('button[data-copy]');
    var wired = 0;
    Array.prototype.forEach.call(buttons, function (btn) {
      var source = document.getElementById(btn.getAttribute('data-copy'));
      if (!source) { return; }
      var label = btn.textContent;
      btn.addEventListener('click', function () {
        navigator.clipboard.writeText(source.textContent).then(function () {
          btn.textContent = 'Copied';
        }, function () {
          btn.textContent = 'Select the text and copy it';
        }).then(function () {
          window.setTimeout(function () { btn.textContent = label; }, 2500);
        });
      });
      wired += 1;
    });
    if (wired) { root.classList.add('can-copy'); }
  }

  function initArticles() {
    var grid = document.getElementById('art-grid');
    if (!grid) { return; }
    var cards = Array.prototype.slice.call(grid.querySelectorAll('.art-card'));
    var chips = Array.prototype.slice.call(document.querySelectorAll('.art-chip'));
    var empty = document.getElementById('art-empty');
    if (!chips.length) { return; }

    function apply(cat) {
      var shown = 0;
      cards.forEach(function (card) {
        var ok = cat === 'all' || card.getAttribute('data-cat') === cat;
        card.hidden = !ok;
        if (ok) { shown += 1; }
      });
      if (empty) { empty.hidden = shown !== 0; }
      chips.forEach(function (chip) {
        chip.setAttribute('aria-pressed', chip.getAttribute('data-cat') === cat ? 'true' : 'false');
      });
    }

    chips.forEach(function (chip) {
      chip.addEventListener('click', function () {
        apply(chip.getAttribute('data-cat') || 'all');
      });
    });
    apply('all');
  }

  function initFactorySkills() {
    var input = document.getElementById('skills-search');
    var grid = document.getElementById('skill-grid');
    if (!input || !grid) { return; }
    var cards = Array.prototype.slice.call(grid.querySelectorAll('.skill-card'));
    var chips = Array.prototype.slice.call(document.querySelectorAll('.skill-chip'));
    var count = document.getElementById('skills-count');
    var empty = document.getElementById('skills-empty');
    var stage = 'all';
    var hay = cards.map(function (card) {
      return ((card.getAttribute('data-search') || '') + ' ' + card.textContent).toLowerCase();
    });

    function apply() {
      var tokens = input.value.toLowerCase().split(/\s+/).filter(Boolean);
      var shown = 0;
      cards.forEach(function (card, i) {
        var ok = stage === 'all' || card.getAttribute('data-stage') === stage;
        for (var t = 0; ok && t < tokens.length; t += 1) {
          if (hay[i].indexOf(tokens[t]) === -1) { ok = false; }
        }
        card.hidden = !ok;
        if (ok) { shown += 1; }
      });
      if (count) { count.textContent = shown + ' of ' + cards.length + ' skills'; }
      if (empty) { empty.hidden = shown !== 0; }
      chips.forEach(function (chip) {
        chip.setAttribute('aria-pressed', chip.getAttribute('data-stage') === stage ? 'true' : 'false');
      });
    }

    input.addEventListener('input', apply);
    input.addEventListener('keydown', function (event) {
      if (event.key === 'Escape') { input.value = ''; apply(); }
    });
    chips.forEach(function (chip) {
      chip.addEventListener('click', function () {
        stage = chip.getAttribute('data-stage') || 'all';
        apply();
      });
    });
    apply();
  }

  document.addEventListener('DOMContentLoaded', function () {
    initCopy();
    initTheme();
    initHub();
    initProofsSearch();
    initFactorySkills();
    initPubSearch();
    initArticles();
    initPrint();
    initSlashShortcut();
  });
}());
